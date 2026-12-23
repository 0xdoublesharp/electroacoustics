import type { CircuitInput, CircuitPoint } from './circuit.js'
import { logFrequencies } from './sampling.js'
import { snapshotCircuit } from './snapshot.js'
import { prepareSweep } from './sweep.js'

export type SensitivityParameter =
  | 'volumeM3'
  | 'driver.fsHz'
  | 'driver.vasM3'
  | 'driver.qes'
  | 'driver.qms'
  | 'driver.reOhms'
  | 'driver.leHenries'
  | 'driver.sdM2'
  | 'driver.l2Henries'
  | 'driver.r2Ohms'
  | 'driver.k2SemiHenries'
  | 'leakageQuality'
  | 'absorptionQuality'
  | 'port.areaM2'
  | 'port.effectiveLengthM'
  | 'port.quality'
  | 'port.lengthScale'
export interface SensitivityVariation {
  parameter: SensitivityParameter
  values: readonly number[]
}
export interface SensitivityOptions {
  minHz: number
  maxHz: number
  points?: number
}
const parameters: readonly string[] = [
  'volumeM3',
  'driver.fsHz',
  'driver.vasM3',
  'driver.qes',
  'driver.qms',
  'driver.reOhms',
  'driver.leHenries',
  'driver.sdM2',
  'driver.l2Henries',
  'driver.r2Ohms',
  'driver.k2SemiHenries',
  'leakageQuality',
  'absorptionQuality',
  'port.areaM2',
  'port.effectiveLengthM',
  'port.quality',
  'port.lengthScale',
]

function withParameter(
  input: CircuitInput,
  parameter: SensitivityParameter,
  value: number,
): CircuitInput {
  if (
    !parameters.includes(parameter) ||
    !Number.isFinite(value) ||
    (parameter === 'driver.leHenries' ? value < 0 : value <= 0)
  )
    throw new RangeError('Scenario parameter or value is invalid')
  const copy = snapshotCircuit(input)
  if (parameter.startsWith('driver.')) {
    const key = parameter.slice(7) as keyof CircuitInput['driver']
    if (copy.driver[key] === undefined)
      throw new RangeError('Coil scenario requires that element in the driver')
    copy.driver[key] = value
  } else if (parameter.startsWith('port.')) {
    const { port } = copy
    if (!port)
      throw new RangeError('Port scenario requires a vented circuit')
    if (parameter === 'port.lengthScale') {
      if (port.effectiveLengthM !== undefined) port.effectiveLengthM *= value
      for (const section of port.ductPath?.sections ?? []) section.lengthMeters *= value
    } else {
      if (port.ductPath && parameter !== 'port.quality')
        throw new RangeError(
          'Distributed port scenarios use port.lengthScale; lumped area/length would be ignored',
        )
      port[
        parameter.slice(5) as 'areaM2' | 'effectiveLengthM' | 'quality'
      ] = value
    }
  } else {
    copy[parameter as 'volumeM3' | 'leakageQuality' | 'absorptionQuality'] =
      value
  }
  return copy
}
function summarize(points: CircuitPoint[], resonanceHz: number) {
  return {
    referenceResonanceHz: resonanceHz,
    peakSplDb: Math.max(...points.map((p) => p.splDb)),
    maxExcursionPeakM: Math.max(...points.map((p) => p.coneExcursionPeakM)),
    maxPortMach: Math.max(...points.map((p) => p.portMach)),
  }
}

/** One-at-a-time physical input scenarios. No enclosure re-solving or automatic
 * retuning occurs. The envelope covers these sampled scenarios, not combinations,
 * probabilities, measurement error or a bound on continuous-frequency extrema.
 */
export function analyzeSensitivity(
  input: CircuitInput,
  variations: readonly SensitivityVariation[],
  options: SensitivityOptions,
) {
  const count = options.points ?? 241
  if (
    !Number.isFinite(options.minHz) ||
    options.minHz <= 0 ||
    !Number.isFinite(options.maxHz) ||
    options.maxHz <= options.minHz ||
    !Number.isSafeInteger(count) ||
    count < 3 ||
    count > 1024
  )
    throw new RangeError(
      'Sensitivity requires positive increasing bounds and 3 to 1024 grid points',
    )
  const total = variations.reduce((sum, v) => sum + v.values.length, 0)
  if (variations.length > 64 || total > 64)
    throw new RangeError('Sensitivity supports at most 64 scenarios')
  const frequencies = logFrequencies(options.minHz, options.maxHz, count)
  const { evaluate: baselineCircuit, resonanceHz: baselineResonance } = prepareSweep(input)
  const cases = variations.flatMap((variation) =>
    variation.values.map((value) => {
      const scenario = withParameter(input, variation.parameter, value)
      return {
        parameter: variation.parameter,
        value,
        ...prepareSweep(scenario),
      }
    }),
  )
  for (const resonance of [baselineResonance, ...cases.map((c) => c.resonanceHz)]) {
    if (resonance > options.minHz && resonance < options.maxHz)
      frequencies.push(resonance)
  }
  const grid = [...new Set(frequencies)].sort((a, b) => a - b)
  const points = grid.map(baselineCircuit)
  const baseline = { points, metrics: summarize(points, baselineResonance) }
  const scenarios = cases.map((scenario, index) => {
    const points = grid.map(scenario.evaluate)
    const metrics = summarize(points, scenario.resonanceHz)
    return {
      id: `scenario-${index + 1}`,
      parameter: scenario.parameter,
      value: scenario.value,
      points,
      metrics,
      resonanceDeltaHz:
        metrics.referenceResonanceHz - baseline.metrics.referenceResonanceHz,
      maxAbsSplDeltaDb: Math.max(
        ...points.map((p, i) => Math.abs(p.splDb - baseline.points[i]!.splDb)),
      ),
    }
  })
  const ranking = [...new Set(variations.map((v) => v.parameter))]
    .map((parameter) => ({
      parameter,
      maxAbsSplDeltaDb: Math.max(
        0,
        ...scenarios
          .filter((s) => s.parameter === parameter)
          .map((s) => s.maxAbsSplDeltaDb),
      ),
    }))
    .sort((a, b) => b.maxAbsSplDeltaDb - a.maxAbsSplDeltaDb)
  return {
    baseline,
    scenarios,
    ranking,
    envelope: grid.map((frequency, index) => {
      const levels = [
        baseline.points[index]!.splDb,
        ...scenarios.map((s) => s.points[index]!.splDb),
      ]
      return {
        frequency,
        minSplDb: Math.min(...levels),
        maxSplDb: Math.max(...levels),
      }
    }),
    metadata: {
      validation: 'equation' as const,
      interpretation:
        'one-at-a-time scenarios; not confidence intervals' as const,
      grid: 'common logarithmic grid plus lossless resonance landmarks' as const,
      minHz: options.minHz,
      maxHz: options.maxHz,
      evaluations: grid.length * (scenarios.length + 1),
    },
  }
}
