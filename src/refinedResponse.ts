import { c, magnitude, mul } from './complex.js'
import { refineCrossing, refineMaximum } from './refine.js'
import { responseGroupDelayMs, summarizeResponse, type ResponsePoint, type ResponseSummaryOptions } from './response.js'
import { sharedWidth } from './sampling.js'

export type ResponseEvaluator = (frequencyHz: number) => ResponsePoint

// Relative offset of the outer phase samples. Extrapolation removes the
// leading truncation error, and the offset keeps phase roundoff negligible.
const phaseStep = 2 ** -14

/** Group delay from the phase slope of an evaluator at one frequency, or null at
 * a pressure null. Phase must turn less than π over the frequencies f(1 ± 2^-14).
 */
export function groupDelayMsAt(evaluate: ResponseEvaluator, frequencyHz: number): number | null {
  if (!Number.isFinite(frequencyHz) || frequencyHz <= 0) throw new RangeError('Group delay requires a positive frequency')
  const slope = (step: number): number | null => {
    const below = frequencyHz - step
    const above = frequencyHz + step
    if (!(below < above && Number.isFinite(above))) throw new RangeError('Group delay exceeds the supported numeric range')
    const low = evaluate(below)
    const high = evaluate(above)
    const scale = [low, high].map(({ pressurePa }) => magnitude(pressurePa))
    if (!scale.every(Number.isFinite)) throw new RangeError('Group delay requires finite pressure')
    if (scale.includes(0)) return null
    // Rotate one phasor by the conjugate of the other. Scaling first keeps the
    // product in range at extreme pressures.
    const turn = mul(c(high.pressurePa.re / scale[1]!, high.pressurePa.im / scale[1]!),
      c(low.pressurePa.re / scale[0]!, -low.pressurePa.im / scale[0]!))
    return -1000 * Math.atan2(turn.im, turn.re) / (2 * Math.PI) / (above - below)
  }
  const coarse = slope(phaseStep * frequencyHz)
  const fine = slope(phaseStep * frequencyHz / 2)
  if (coarse === null || fine === null) return null
  const delay = fine + (fine - coarse) / 3
  if (!Number.isFinite(delay)) throw new RangeError('Group delay exceeds the supported numeric range')
  return delay
}

type Sample = { x: number; value: number }

const highest = (samples: readonly Sample[]) => samples.reduce((a, b) => b.value > a.value ? b : a)

/** Refine the sampled maximum, both band ends, and every other sampled peak
 * that could rise between its neighbors by more than 1e-9 of the unit, which
 * defaults to the size of the maximum.
 */
function refineMaxima(all: readonly Sample[], value: (frequency: number) => number,
  { minHz, maxHz }: { minHz: number; maxHz: number }, unit?: number): Sample[] {
  // Landmarks can lie within roundoff of each other. The highest sample stands
  // for such a group, so that its neighbors bracket the whole peak.
  const samples: Sample[] = []
  let start = -Infinity
  for (const sample of all) {
    if (sample.x - start > sharedWidth * sample.x) {
      samples.push(sample)
      start = sample.x
    } else if (sample.value > samples.at(-1)!.value) samples[samples.length - 1] = sample
  }
  const top = highest(samples)
  return samples.flatMap((sample, i) => {
    const left = samples[i - 1]
    const right = samples[i + 1]
    if (left && right && sample !== top) {
      if (sample.value < left.value || sample.value < right.value) return []
      // A concave peak rises no further than the chord slopes on either side
      // allow. Roundoff on a flat response stays below the threshold.
      const before = sample.x - left.x
      const after = right.x - sample.x
      const rise = Math.max((sample.value - left.value) / before * after, (sample.value - right.value) / after * before)
      if (!(rise > 1e-9 * (unit ?? Math.abs(top.value)))) return []
    }
    return [refineMaximum(value, left?.x ?? minHz, sample.x, right?.x ?? maxHz)]
  })
}

/** Summarize a sampled response, then use its evaluator to remove the sampling
 * error. Each sampled extremum is refined between its neighbors, and each
 * cutoff is refined inside its bracket. A feature with no trace in the samples
 * stays missing.
 */
export function refineResponseSummary(source: ResponseEvaluator, points: readonly ResponsePoint[],
  options: ResponseSummaryOptions) {
  const summary = summarizeResponse(points, options)
  const { band } = summary
  const evaluate = (frequency: number) => {
    const point = source(frequency)
    if (![point.splDb, magnitude(point.impedanceOhms)].every(Number.isFinite)) throw new RangeError('Invalid response sample')
    return point
  }
  const delays = responseGroupDelayMs(points)
  const sweep = { minHz: points[0]!.frequency, maxHz: points.at(-1)!.frequency }
  // Never extrapolate past the swept grid; a digital filter can end at Nyquist.
  const effective = { minHz: Math.max(band.minHz, sweep.minHz), maxHz: Math.min(band.maxHz, sweep.maxHz) }
  const sampled = (value: (point: ResponsePoint, index: number) => number, { minHz, maxHz } = effective): Sample[] =>
    points.flatMap((point, i) => point.frequency >= minHz && point.frequency <= maxHz
      ? [{ x: point.frequency, value: value(point, i) }] : [])
  const spl = (frequency: number) => evaluate(frequency).splDb
  const peaksIn = (range: typeof band) => refineMaxima(sampled(({ splDb }) => splDb, range), spl, range, 1)
  const dipsIn = (range: typeof band) =>
    refineMaxima(sampled(({ splDb }) => -splDb, range), (frequency) => -spl(frequency), range, 1)
  const peaks = peaksIn(effective)
  const dips = dipsIn(effective)
  const maxSplDb = highest(peaks).value
  const minSplDb = -highest(dips).value
  const rippleDb = maxSplDb - minSplDb
  if (!Number.isFinite(rippleDb)) throw new RangeError('Response ripple exceeds the supported numeric range')
  const referenceSplDb = summary.referenceKind === 'explicit' ? summary.referenceSplDb : maxSplDb
  const lowest = highest(refineMaxima(sampled(({ impedanceOhms }) => -magnitude(impedanceOhms)),
    (frequency) => -magnitude(evaluate(frequency).impedanceOhms), effective))

  // A refined extremum can cross a level that its neighboring samples do not.
  // Cutoffs use the whole sweep, so a band does not limit those extrema.
  const sameAsSweep = effective.minHz === sweep.minHz && effective.maxHz === sweep.maxHz
  const levels = [...points.map(({ frequency, splDb }) => ({ x: frequency, value: splDb })),
    ...peaks, ...(sameAsSweep ? [] : peaksIn(sweep)),
    ...[...dips, ...(sameAsSweep ? [] : dipsIn(sweep))].map(({ x, value }) => ({ x, value: -value }))].sort((a, b) => a.x - b.x)
  const cutoff = (dropDb: number): number | null => {
    const level = referenceSplDb - dropDb
    const index = levels.findIndex(({ value }, i) => i > 0 && levels[i - 1]!.value < level && value >= level)
    return index < 0 ? null : refineCrossing((frequency) => spl(frequency) < level, levels[index - 1]!.x, levels[index]!.x)
  }

  // Keep the result in the effective band and both phase samples in the sweep.
  const lowestHz = Math.max(effective.minHz, sweep.minHz * (1 + 2 * phaseStep))
  const highestHz = Math.min(effective.maxHz, sweep.maxHz * (1 - phaseStep))
  const inside = (frequency: number) => Math.min(highestHz, Math.max(lowestHz, frequency))
  const slopes = sampled((_, i) => delays[i] ?? -Infinity)
  // A band too narrow for the phase samples keeps its sampled maximum.
  const slowest = highest(lowestHz <= highestHz ? refineMaxima(slopes,
    (frequency) => groupDelayMsAt(evaluate, inside(frequency)) ?? -Infinity, effective)
    .map(({ x, value }) => ({ x: inside(x), value })) : slopes)
  const delay = Number.isFinite(slowest.value) ? slowest : null
  return {
    ...summary, referenceSplDb, f3Hz: cutoff(3), f6Hz: cutoff(6), f10Hz: cutoff(10),
    minSplDb, maxSplDb, rippleDb,
    minimumImpedance: { value: -lowest.value, frequency: lowest.x },
    maxGroupDelayMs: delay && delay.value, maxGroupDelayHz: delay && delay.x,
  }
}
