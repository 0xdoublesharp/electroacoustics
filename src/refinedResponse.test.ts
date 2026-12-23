import { expect, it } from 'vitest'
import {
  boundMinimumImpedance, createCircuit, createFilteredCircuit, groupDelayMsAt, refineResponseSummary, sweepCircuit,
  verifyMinimumImpedanceCertificate, type CircuitInput, type FilterChain, type ResponsePoint,
} from './index.js'
import { refineCrossing, refineMaximum } from './refine.js'
import { circuitFixture } from './testFixtures.js'

const vented: CircuitInput = { ...circuitFixture, driver: { ...circuitFixture.driver, leHenries: 7e-4 },
  leakageQuality: 15, absorptionQuality: 30, port: { areaM2: 0.012, effectiveLengthM: 0.4, quality: 7 } }

/** Second-order high-pass with a known cutoff, peak, and group delay. */
const corner = 40
const q = 1.2
function highpass(frequency: number): ResponsePoint {
  const x = frequency / corner
  const re = 1 - x * x
  const im = x / q
  const size = re * re + im * im
  const pressurePa = { re: -x * x * re / size, im: x * x * im / size }
  return { frequency, pressurePa, splDb: 20 * Math.log10(x * x / Math.sqrt(size)),
    impedanceOhms: { re: 5 + (x - 1.5) ** 2, im: 0 } }
}
const delayMs = (frequency: number) => {
  const x = frequency / corner
  return 1000 * (1 + x * x) / q / ((1 - x * x) ** 2 + (x / q) ** 2) / (2 * Math.PI * corner)
}
const coarse = [8, 14, 25, 37, 51, 70, 110, 200, 400].map(highpass)

it('bisects to adjacent numbers and stops for undefined bounds', () => {
  expect(refineCrossing((x) => x * x < 2, 1, 2)).toBe(Math.SQRT2)
  expect(refineCrossing(() => true, 1, NaN)).toBeNaN()
  expect(refineCrossing(() => true, NaN, 2)).toBe(2)
})

it('evaluates group delay from the phase slope', () => {
  for (const frequency of [9, 40, 41.3, 150]) expect(groupDelayMsAt(highpass, frequency)! / delayMs(frequency)).toBeCloseTo(1, 8)
  const scaled = (factor: number) => (frequency: number) => {
    const { pressurePa: { re, im }, ...point } = highpass(frequency)
    return { ...point, pressurePa: { re: re * factor, im: im * factor } }
  }
  for (const factor of [1e-200, 1e200]) expect(groupDelayMsAt(scaled(factor), 40)! / delayMs(40)).toBeCloseTo(1, 8)
  expect(groupDelayMsAt(scaled(0), 40)).toBeNull()
  expect(() => groupDelayMsAt(scaled(Infinity), 40)).toThrow('finite pressure')
  for (const frequency of [0, -1, NaN, Infinity]) expect(() => groupDelayMsAt(highpass, frequency)).toThrow(RangeError)
  // One of the two phase differences can land on a null.
  let call = 0
  expect(groupDelayMsAt((frequency) => scaled(++call > 2 ? 0 : 1)(frequency), 40)).toBeNull()
})

it('removes the sampling error from a coarse summary', () => {
  const summary = refineResponseSummary(highpass, coarse, { reference: { kind: 'explicit', splDb: 0 } })
  // |H|² = x⁴/((1 − x²)² + x²/q²) equals g at the positive root in x².
  const cutoff = (dropDb: number) => {
    const g = 10 ** (dropDb / 10)
    const b = 1 / q ** 2 - 2
    return corner * Math.sqrt((b + Math.sqrt(b * b - 4 * (1 - g))) / (2 * (g - 1)))
  }
  expect(summary.f3Hz).toBeCloseTo(cutoff(3), 9)
  expect(summary.f6Hz).toBeCloseTo(cutoff(6), 9)
  expect(summary.f10Hz).toBeCloseTo(cutoff(10), 9)
  const peakX = Math.sqrt(1 / (1 - 1 / (2 * q * q)))
  expect(summary.maxSplDb).toBeCloseTo(highpass(peakX * corner).splDb, 12)
  expect(summary.minSplDb).toBe(coarse[0]!.splDb)
  expect(summary.rippleDb).toBe(summary.maxSplDb - summary.minSplDb)
  expect(summary.minimumImpedance.value).toBeCloseTo(5, 12)
  expect(summary.minimumImpedance.frequency).toBeCloseTo(60, 4)
  let slowest = 0
  for (let hz = 20; hz < 60; hz += 0.001) slowest = Math.max(slowest, delayMs(hz))
  expect(summary.maxGroupDelayMs! / slowest).toBeCloseTo(1, 7)
  expect(delayMs(summary.maxGroupDelayHz!) / slowest).toBeCloseTo(1, 7)
})

it('uses the refined peak as a band-peak reference and evaluates the band edges', () => {
  const band = { minHz: 45, maxHz: 90 }
  const summary = refineResponseSummary(highpass, coarse, { band, reference: { kind: 'band-peak' } })
  expect(summary.referenceSplDb).toBe(summary.maxSplDb)
  expect(highpass(summary.f3Hz!).splDb).toBeCloseTo(summary.maxSplDb - 3, 12)
  expect(summary.minSplDb).toBe(Math.min(highpass(45).splDb, highpass(90).splDb))
  expect(summary.maxGroupDelayHz).toBe(45)
  const high = refineResponseSummary(highpass, coarse.slice(4), { reference: { kind: 'band-peak' } })
  expect(high.f3Hz).toBeNull()
})

it('reports no group delay when the pressure vanishes', () => {
  const silent = (frequency: number): ResponsePoint => ({ ...highpass(frequency), pressurePa: { re: 0, im: 0 }, splDb: -100 })
  const options = { reference: { kind: 'explicit', splDb: 0 } } as const
  expect(refineResponseSummary(silent, coarse.map(({ frequency }) => silent(frequency)), options)).toMatchObject({
    maxGroupDelayMs: null, maxGroupDelayHz: null })
  expect(refineResponseSummary(silent, coarse, options).maxGroupDelayMs).toBeNull()
})

it('evaluates filtered points that match a filtered sweep', () => {
  const filter: FilterChain = { highpassHz: 23, gainDb: 2, digital: { sampleRateHz: 48000,
    stages: [{ kind: 'peaking', frequencyHz: 52, gainDb: 4, q: 2 }] } }
  const { points } = sweepCircuit(vented, { minHz: 12, maxHz: 130, filter })
  const at = createFilteredCircuit(vented, filter)
  for (const point of points.slice(0, 20)) expect(at(point.frequency)).toEqual(point)
  expect(createFilteredCircuit(vented)(40)).toEqual(createCircuit(vented)(40))
})

it('bounds the minimum impedance over a band', () => {
  const at = createCircuit(vented)
  let sampled = Infinity
  for (let hz = 20; hz <= 200; hz += 0.01) sampled = Math.min(sampled, Math.hypot(at(hz).impedanceOhms.re, at(hz).impedanceOhms.im))
  for (const options of [{ minHz: 20, maxHz: 200 }, { minHz: 20, maxHz: 200, relativeTolerance: 1e-5, maxSplits: 8192 }]) {
    const bound = boundMinimumImpedance(vented, options)
    expect(bound).toMatchObject({ status: 'resolved', reason: null })
    expect(bound.lowerOhms).toBeLessThanOrEqual(sampled)
    expect(bound.upperOhms! * (1 + 1e-9)).toBeGreaterThanOrEqual(sampled / (1 + (options.relativeTolerance ?? 1e-3)))
    expect(bound.upperOhms! / bound.lowerOhms! - 1).toBeLessThanOrEqual(options.relativeTolerance ?? 1e-3)
    const certificate = JSON.parse(JSON.stringify(bound.certificate))
    expect(verifyMinimumImpedanceCertificate(vented, options, certificate)).toBe(true)
    expect(verifyMinimumImpedanceCertificate(vented, options,
      { ...certificate, safeInputVoltageRms: bound.upperOhms! * 1.001 })).toBe(false)
  }
  const limited = boundMinimumImpedance(vented, { minHz: 20, maxHz: 200, maxSplits: 0 })
  expect(limited).toMatchObject({ status: 'unresolved', reason: 'subdivision-budget', splits: 0 })
  expect(limited.certificate).toBeUndefined()
  expect(() => boundMinimumImpedance(vented, { minHz: 20, maxHz: 200, relativeTolerance: 0 })).toThrow(RangeError)
  const { certificate } = boundMinimumImpedance(vented, { minHz: 20, maxHz: 200 })
  expect(verifyMinimumImpedanceCertificate(vented, null as never, certificate!)).toBe(false)
})

const curve = (splAt: (frequency: number) => number) => (frequency: number): ResponsePoint =>
  ({ frequency, splDb: splAt(frequency), pressurePa: { re: 10 ** (splAt(frequency) / 20), im: 0 }, impedanceOhms: { re: 5, im: 0 } })
const peak = { reference: { kind: 'band-peak' as const } }

it('brackets cutoffs with refined extrema', () => {
  const at = curve((frequency) => -((frequency - 10) ** 2))
  expect(refineResponseSummary(at, [5, 8, 13, 15].map(at), peak).f3Hz).toBeCloseTo(10 - Math.sqrt(3), 9)
})

it('compares every sampled peak and dip after refinement', () => {
  const at = curve((frequency) => Math.max(-((frequency - 10) ** 2), 8 - 10 * (frequency - 21) ** 2))
  const summary = refineResponseSummary(at, [6, 10, 14, 18, 20, 22, 24].map(at), peak)
  expect(summary.maxSplDb).toBeCloseTo(8, 9)
  expect(summary.f3Hz).toBeCloseTo(21 - Math.sqrt(0.3), 9)
  // A flat response has no peak worth refining away from its ends.
  let calls = 0
  const flat = curve((frequency) => frequency === 50 ? 1 : frequency % 2 * 1e-14)
  const counted = (frequency: number) => { calls++; return flat(frequency) }
  expect(refineResponseSummary(counted, Array.from({ length: 101 }, (_, i) => i + 1).map(flat), peak).maxSplDb).toBe(1)
  expect(calls).toBeLessThan(2500)
})

it('keeps group delay samples below Nyquist', () => {
  const at = createFilteredCircuit(vented, { digital: { sampleRateHz: 2000,
    stages: [{ kind: 'high-shelf', frequencyHz: 800, slope: 1, gainDb: 9 }] } })
  const summary = refineResponseSummary(at, [300, 500, 700, 1000].map(at), peak)
  expect(summary.maxGroupDelayHz).toBeGreaterThan(700)
  expect(summary.maxGroupDelayHz).toBeLessThan(1000)
  expect(summary.maxGroupDelayMs).toBeGreaterThan(0)
})

it('ends and rejects searches without numeric room', () => {
  const tiny = Number.MIN_VALUE
  let calls = 0
  const best = refineMaximum((x) => { if (++calls > 100) throw new Error('No progress'); return x / tiny }, tiny, tiny, 2 * tiny)
  expect(best).toEqual({ x: 2 * tiny, value: 2 })
  expect(() => groupDelayMsAt(curve(() => 0), tiny)).toThrow('numeric range')
  expect(() => groupDelayMsAt(curve(() => 0), Number.MAX_VALUE)).toThrow('numeric range')
  const phase = (frequency: number) => ({ ...curve(() => 0)(1), frequency,
    pressurePa: { re: Math.cos(frequency / 1e-310), im: Math.sin(frequency / 1e-310) } })
  expect(() => groupDelayMsAt(phase, 1e-310)).toThrow('numeric range')
})

it('rejects a minimum-impedance tolerance that is not a positive number', () => {
  for (const relativeTolerance of ['0.01', true, 0, -1, NaN, Infinity] as number[])
    expect(() => boundMinimumImpedance(vented, { minHz: 20, maxHz: 30, relativeTolerance })).toThrow('relative tolerance')
})

it('skips group delay at an isolated pressure null', () => {
  const at = (frequency: number) => frequency === 51 ? { ...highpass(51), pressurePa: { re: 0, im: 0 } } : highpass(frequency)
  const frequencies = [25, 37, 45, 51, 70, 110]
  const summary = refineResponseSummary(at, frequencies.map(at), peak)
  const expected = refineResponseSummary(highpass, frequencies.map(highpass), peak)
  expect(summary.maxGroupDelayMs! / expected.maxGroupDelayMs!).toBeCloseTo(1, 6)
})

it('brackets a delay peak across samples that nearly coincide', () => {
  const near = 37.27
  const at = createCircuit(vented)
  const dense = refineResponseSummary(at, Array.from({ length: 400 }, (_, i) => 10 * 20 ** (i / 399)).map(at), peak)
  const f0 = dense.maxGroupDelayHz!
  for (const offset of [0.99, 1.01]) {
    const points = [10, 15, 0.9 * f0, offset * f0, offset * f0 + 2e-11, 1.1 * f0, 70, 200].map(at)
    expect(refineResponseSummary(at, points, peak).maxGroupDelayMs! / dense.maxGroupDelayMs!).toBeCloseTo(1, 8)
  }
  const tied = curve((frequency) => -((frequency - 38) ** 2))
  expect(refineResponseSummary(tied, [30, near, near + 1e-11, 39.5, 50].map(tied), peak).maxSplDb).toBeCloseTo(0, 9)
})

it('rejects an evaluator that leaves the finite range', () => {
  const points = coarse
  for (const changed of [{ splDb: NaN }, { splDb: -Infinity }, { impedanceOhms: { re: Infinity, im: 0 } }])
    expect(() => refineResponseSummary((frequency) => ({ ...highpass(frequency), ...changed }), points, peak)).toThrow('response sample')
  const steep = (frequency: number): ResponsePoint => ({
    frequency, splDb: frequency === 10 ? 0 : frequency < 10 ? -1.7e308 : 1.7e308,
    pressurePa: { re: 1, im: 0 }, impedanceOhms: { re: 5, im: 0 },
  })
  expect(() => refineResponseSummary(steep, [9, 10, 11].map((frequency) => ({ ...steep(10), frequency })),
    { band: { minHz: 9, maxHz: 11 }, reference: { kind: 'explicit', splDb: 0 } })).toThrow('ripple')
})

it('intersects a wider requested band with the swept range without crossing Nyquist', () => {
  const filter: FilterChain = { digital: { sampleRateHz: 400,
    stages: [{ kind: 'peaking', frequencyHz: 80, gainDb: 4, q: 2 }] } }
  const at = createFilteredCircuit(vented, filter)
  const { points } = sweepCircuit(vented, { minHz: 20, maxHz: 200, filter })
  const band = { minHz: 10, maxHz: 201 }
  const summary = refineResponseSummary(at, points, { band, reference: { kind: 'band-peak' } })
  expect(summary.band).toEqual(band)
  expect(summary.minimumImpedance.frequency).toBeGreaterThanOrEqual(20)
  expect(summary.minimumImpedance.frequency).toBeLessThanOrEqual(200)
  expect(summary.maxGroupDelayHz!).toBeGreaterThanOrEqual(20)
  expect(summary.maxGroupDelayHz!).toBeLessThanOrEqual(200)
})

it('handles very large minimum-impedance relative tolerances without overflowing', () => {
  const options = { minHz: 20, maxHz: 200, relativeTolerance: 1e307 }
  const bound = boundMinimumImpedance(vented, options)
  expect(bound.status).toBe('resolved')
  expect(verifyMinimumImpedanceCertificate(vented, options, bound.certificate!)).toBe(true)
})

it('snapshots the filter of a circuit evaluator', () => {
  const biquad = { kind: 'biquad' as const, b0: 0.5, b1: 0, b2: 0, a1: 0, a2: 0 }
  const filter = { gainDb: 3, digital: { sampleRateHz: 48000, stages: [
    { kind: 'peaking' as const, frequencyHz: 50, q: 2, gainDb: 6 }, biquad] } }
  const at = createFilteredCircuit(vented, filter)
  const before = at(45)
  expect(before).toEqual(sweepCircuit(vented, { minHz: 45, maxHz: 90, filter }).points[0])
  filter.gainDb = 0
  biquad.b0 = 1
  filter.digital.stages.pop()
  expect(at(45)).toEqual(before)
  expect(() => createFilteredCircuit(vented, { digital: { sampleRateHz: 80, stages: [{ ...filter.digital.stages[0]!, frequencyHz: 50 } as never] } }))
    .toThrow('below Nyquist')
  expect(() => createFilteredCircuit(vented, { digital: { sampleRateHz: 48000, stages: [{ ...biquad, a2: 2 }] } })).toThrow('unit circle')
  expect(createFilteredCircuit(vented, { gainDb: 0 })(45)).toEqual(createCircuit(vented)(45))
})

it('keeps the highest of samples that nearly coincide', () => {
  const at = (frequency: number): ResponsePoint => {
    const bump = Math.exp(-(((frequency - 100.00000005) / 1e-9) ** 2))
    return { frequency, splDb: 10 * bump, pressurePa: { re: 10 ** (bump / 2), im: 0 }, impedanceOhms: { re: 8 - 6 * bump, im: 0 } }
  }
  const summary = refineResponseSummary(at, [80, 90, 100, 100.00000005, 110, 120].map(at), peak)
  expect(summary.maxSplDb).toBe(10)
  expect(summary.minimumImpedance).toEqual({ value: 2, frequency: 100.00000005 })
})

it('finds cutoffs outside the reference band', () => {
  const at = curve((frequency) => Math.max(-40 * (frequency - 2.3) ** 2, -5 * (frequency - 6) ** 2))
  const points = [1, 2, 3, 4, 5, 6, 7].map(at)
  const banded = refineResponseSummary(at, points, { ...peak, band: { minHz: 5, maxHz: 7 } })
  expect(banded.f3Hz).toBeCloseTo(2.3 - Math.sqrt(3 / 40), 9)
  expect(banded.f3Hz).toBe(refineResponseSummary(at, points, peak).f3Hz)
})

it('keeps delay samples in the covered range and the result in the band', () => {
  const within = (low: number, high: number) => (frequency: number): ResponsePoint => {
    if (frequency < low || frequency > high) throw new RangeError('Outside the evaluated range')
    const phase = -((frequency / 40) ** 2)
    return { frequency, splDb: 0, pressurePa: { re: Math.cos(phase), im: Math.sin(phase) }, impedanceOhms: { re: 5, im: 0 } }
  }
  const at = within(100, 200)
  const wide = refineResponseSummary(at, [100, 120, 150, 180, 200].map(at), peak)
  expect(wide.maxGroupDelayMs! / (1000 * 2 * 200 / 1600 / (2 * Math.PI))).toBeCloseTo(1, 3)
  const falling = (frequency: number) => ({ ...at(frequency), pressurePa: { ...at(frequency).pressurePa, im: -at(frequency).pressurePa.im } })
  expect(refineResponseSummary(falling, [100, 120, 150, 180, 200].map(falling), peak).maxGroupDelayHz).toBeCloseTo(100, 1)
  const band = { minHz: 199.999, maxHz: 200 }
  const narrow = refineResponseSummary(at, [199, 200].map(at), { ...peak, band })
  expect(narrow.maxGroupDelayHz).toBe(200)
  expect(narrow.maxGroupDelayMs).toBeGreaterThan(0)
  const short = within(100, 100.001)
  expect(refineResponseSummary(short, [100, 100.001].map(short), peak).maxGroupDelayMs).toBeGreaterThan(0)
})

it('refines secondary extrema at any impedance scale', () => {
  const at = (frequency: number): ResponsePoint => ({ ...curve(() => 0)(frequency), impedanceOhms: { im: 0,
    re: 1e-10 * Math.min(1.5 + (frequency - 15) ** 2, 0.5 + 8 * (frequency - 35.5) ** 2) } })
  const { value, frequency } = refineResponseSummary(at, [10, 15, 20, 30, 35, 36, 40].map(at), peak).minimumImpedance
  expect(value / 5e-11).toBeCloseTo(1, 9)
  expect(frequency).toBeCloseTo(35.5, 6)
})
