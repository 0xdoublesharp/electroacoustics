import type { BandOutputLimitOptions } from './bandOutputLimit.js'
import type { CircuitInput, ThieleSmallDriver } from './circuit.js'
import type { DuctPath, DuctSection } from './ductAcoustics.js'
import { designDigitalStages, type DigitalFilterChain, type FilterChain } from './filters.js'
import type { DriverImpedanceFit, ImpedanceFitOptions, ImpedanceSample } from './impedance.js'
import type { EnclosureFitRange } from './impedanceCert.js'
import type { PassiveRadiator } from './passiveRadiator.js'

type Keys<T> = { [K in keyof Required<T>]: true }

/** Copy an object with its modeled fields as own properties. Spread and JSON
 * skip getters and defaults that a class instance keeps on its prototype, so
 * code that reads those fields directly would use a different model.
 */
function own<T extends object>(source: T, keys: Keys<T>): T {
  const copy = { ...source }
  // A missing object stays empty, so validation reports it.
  const fields = Object(source) as T
  for (const key of Object.keys(keys) as (keyof T)[]) {
    if (Object.hasOwn(copy, key)) continue
    const value = fields[key]
    if (value !== undefined) copy[key] = value
  }
  return copy
}

const driverKeys: Keys<ThieleSmallDriver> = { fsHz: true, vasM3: true, qes: true, qms: true, reOhms: true,
  leHenries: true, sdM2: true, l2Henries: true, r2Ohms: true, k2SemiHenries: true }
const mediumKeys: Keys<CircuitInput['medium']> = { densityKgM3: true, soundSpeedMps: true }
const radiatorKeys: Keys<PassiveRadiator> = { movingMassKg: true, complianceMPerN: true,
  mechanicalResistanceNsPerM: true, sdM2: true, quantity: true }
const portKeys: Keys<NonNullable<CircuitInput['port']>> = { areaM2: true, effectiveLengthM: true, quality: true, ductPath: true }
const pathKeys: Keys<DuctPath> = { sections: true, count: true, inletCorrectionMeters: true, outletCorrectionMeters: true,
  junctionInertanceLengthsMeters: true, inertanceFactor: true, complianceFactor: true }
const sectionKeys: Keys<DuctSection> = { lengthMeters: true, inletAreaSquareMeters: true, outletAreaSquareMeters: true, profile: true }
const inputKeys: Keys<CircuitInput> = { driver: true, volumeM3: true, voltageRms: true, quantity: true, seriesDrivers: true,
  medium: true, leakageQuality: true, absorptionQuality: true, port: true, passiveRadiator: true, distanceM: true,
  radiationSolidAngle: true }
const bandKeys: Keys<BandOutputLimitOptions> = { minHz: true, maxHz: true, xmaxMeters: true, ratedPowerWattsPerDriver: true,
  toleranceDb: true, maxSplits: true, filter: true, maxPortMach: true, maxAmplifierVoltageRms: true,
  maxAmplifierCurrentRms: true, maxRadiatorExcursionPeakM: true }

const filterKeys: Keys<FilterChain> = { highpassHz: true, highpassType: true, lowpassHz: true, gainDb: true,
  delaySeconds: true, digital: true }

type KeysOfUnion<T> = T extends unknown ? keyof T : never
type Stage = DigitalFilterChain['stages'][number]
const digitalKeys: Keys<DigitalFilterChain> = { sampleRateHz: true, stages: true }
const stageKeys: { [K in KeysOfUnion<Stage>]: true } = { kind: true, frequencyHz: true, gainDb: true, q: true, slope: true,
  b0: true, b1: true, b2: true, a1: true, a2: true }

/** Copy a list, leaving a missing entry or a value that is not a list for validation. */
const each = <T>(values: readonly T[], copy: (value: T) => T): T[] =>
  Array.isArray(values) ? Array.from(values, (value: T) => value == null ? value : copy(value)) : values as T[]

function snapshotFilter(source: FilterChain): FilterChain {
  const chain = own(source, filterKeys)
  if (chain.digital) {
    const digital = own(chain.digital, digitalKeys) as { sampleRateHz: number; stages: readonly Stage[] }
    digital.stages = each(digital.stages, (stage) => own(stage, stageKeys as Keys<Stage>))
    chain.digital = digital
  }
  return chain
}

/** Copy a filter chain, designing or checking each digital stage once. */
export function designedFilter(source: FilterChain): FilterChain {
  const chain = snapshotFilter(source)
  if (chain.digital) {
    const { sampleRateHz, stages } = chain.digital
    chain.digital = { sampleRateHz, stages: designDigitalStages(stages, sampleRateHz) }
  }
  return chain
}

const fitKeys: Keys<ImpedanceFitOptions> = { maxIterations: true, tolerance: true, normalizedStepTolerance: true,
  maxRefinementSteps: true }
const driverFitKeys: Keys<DriverImpedanceFit> = { ...fitKeys, initial: true, medium: true, freeAir: true, perturbed: true, bounds: true }

export const snapshotDriver = (driver: ThieleSmallDriver) => own(driver, driverKeys)
export function snapshotBandOptions(source: Readonly<BandOutputLimitOptions>): BandOutputLimitOptions {
  const options = own(source, bandKeys)
  return options.filter ? { ...options, filter: snapshotFilter(options.filter) } : options
}

const sampleKeys: Keys<ImpedanceSample> = { frequency: true, impedanceOhms: true }
const rangeKeys = { min: true, max: true } as const
const fittedRangeKeys: Keys<EnclosureFitRange> = { ...rangeKeys, parameter: true }
const perturbationKeys: Keys<DriverImpedanceFit['perturbed']> = { condition: true, samples: true }
type Condition = DriverImpedanceFit['perturbed']['condition']
const conditionKeys: { [K in KeysOfUnion<Condition>]: true } = { kind: true, massKg: true, volumeM3: true }

export const snapshotSamples = (samples: readonly ImpedanceSample[]) => {
  if (Array.isArray(samples) && samples.length > 4096)
    throw new RangeError('Supply 1 to 4096 impedance samples')
  return each(samples, (source) => {
    const sample = own(source, sampleKeys)
    if (typeof sample.impedanceOhms === 'object' && sample.impedanceOhms)
      sample.impedanceOhms = own(sample.impedanceOhms, { re: true, im: true })
    return sample
  })
}
export const snapshotFitRanges = (ranges: readonly EnclosureFitRange[]) => each(ranges, (range) => own(range, fittedRangeKeys))
export const snapshotFitOptions = (options: ImpedanceFitOptions) => own(options, fitKeys)
export const snapshotRadiator = (radiator: PassiveRadiator) => own(radiator, radiatorKeys)
const snapshotMedium = (medium: CircuitInput['medium']) => own(medium, mediumKeys)

export function snapshotDriverFit(source: DriverImpedanceFit): DriverImpedanceFit {
  const options = own(source, driverFitKeys)
  options.initial = snapshotDriver(options.initial)
  options.medium = snapshotMedium(options.medium)
  options.freeAir = snapshotSamples(options.freeAir)
  if (options.perturbed) {
    const { condition, samples, ...rest } = own(options.perturbed, perturbationKeys)
    options.perturbed = { ...rest, condition: condition && own(condition, conditionKeys as Keys<Condition>),
      samples: snapshotSamples(samples) }
  }
  if (options.bounds) {
    const bounds = own(options.bounds, driverKeys as Keys<typeof options.bounds>)
    options.bounds = Object.fromEntries(Object.entries(bounds).map(([key, range]) =>
      [key, range && own(range, rangeKeys)]))
  }
  return options
}

export function snapshotCircuit(source: CircuitInput): CircuitInput {
  const input = own(source, inputKeys)
  input.driver = snapshotDriver(input.driver)
  input.medium = snapshotMedium(input.medium)
  if (input.passiveRadiator) input.passiveRadiator = snapshotRadiator(input.passiveRadiator)
  if (input.port) {
    const port = own(input.port, portKeys)
    if (port.ductPath) {
      const path = own(port.ductPath, pathKeys)
      path.sections = each(path.sections, (section) => own(section, sectionKeys))
      if (Array.isArray(path.junctionInertanceLengthsMeters))
        path.junctionInertanceLengthsMeters = [...path.junctionInertanceLengthsMeters]
      port.ductPath = path
    }
    input.port = port
  }
  return input
}
