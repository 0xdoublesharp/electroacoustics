import { describe, expect, it } from 'vitest'
import {
  composeFilters,
  lr24AttenuationDb,
  lr24Transfer,
  bw24Transfer,
  bw24AttenuationDb,
} from './filters'

describe('BW24 high-pass', () => {
  it('matches fourth-order Butterworth magnitude and phase', () => {
    for (const ratio of [0.01, 0.5, 1, 2, 100]) {
      const transfer = bw24Transfer(100 * ratio, 100)
      const magnitude = 1 / Math.sqrt(1 + ratio ** -8)
      expect(Math.hypot(transfer.re, transfer.im)).toBeCloseTo(magnitude, 12)
      expect(bw24AttenuationDb(100 * ratio, 100)).toBeCloseTo(
        20 * Math.log10(magnitude),
        10,
      )
    }
    const cutoff = bw24Transfer(100, 100)
    expect(cutoff.re).toBeCloseTo(-Math.SQRT1_2, 12)
    expect(cutoff.im).toBeCloseTo(0, 12)
    // Independent fourth-order denominator: s^4 + a*s^3 + b*s^2 + a*s + 1.
    const a = Math.sqrt(4 + 2 * Math.SQRT2)
    const b = 2 + Math.SQRT2
    const r = 0.5
    const re = r ** 4 - b * r ** 2 + 1
    const im = a * (r - r ** 3)
    const below = bw24Transfer(50, 100)
    expect(below.re).toBeCloseTo((r ** 4 * re) / (re ** 2 + im ** 2), 12)
    expect(below.im).toBeCloseTo((-(r ** 4) * im) / (re ** 2 + im ** 2), 12)
  })

  it('selects BW24 in a chain while retaining an LR24 low-pass', () => {
    const transfer = composeFilters(100, {
      highpassHz: 100,
      highpassType: 'BW24',
      lowpassHz: 100,
    })
    expect(transfer.re).toBeCloseTo(Math.SQRT1_2 / 2, 12)
    expect(transfer.im).toBeCloseTo(0, 12)
  })

  it('validates input and keeps extreme finite ratios stable', () => {
    for (const invalid of [0, -1, NaN, Infinity]) {
      expect(() => bw24Transfer(invalid, 20)).toThrow()
      expect(() => bw24Transfer(20, invalid)).toThrow()
      expect(() => bw24AttenuationDb(invalid, 20)).toThrow()
      expect(() => bw24AttenuationDb(20, invalid)).toThrow()
    }
    expect(() =>
      composeFilters(20, { highpassHz: 20, highpassType: 'junk' as 'BW24' }),
    ).toThrow(/type/i)
    expect(bw24Transfer(Number.MIN_VALUE, Number.MAX_VALUE)).toEqual({
      re: 0,
      im: 0,
    })
    expect(bw24Transfer(Number.MAX_VALUE, Number.MIN_VALUE)).toEqual({
      re: 1,
      im: 0,
    })
    expect(
      Number.isFinite(bw24AttenuationDb(Number.MIN_VALUE, Number.MAX_VALUE)),
    ).toBe(true)
  })
})

describe('LR24 filters', () => {
  it('rejects an invalid filter kind consistently in transfer and attenuation APIs', () => {
    expect(() => lr24Transfer(20, 10, 'bandpass' as 'lowpass')).toThrow(/kind/i)
    expect(() => lr24AttenuationDb(20, 10, 'bandpass' as 'lowpass')).toThrow(
      /kind/i,
    )
  })

  it('matches independent analytic magnitudes and phases with exp(j omega t)', () => {
    for (const kind of ['lowpass', 'highpass'] as const) {
      const cutoff = lr24Transfer(100, 100, kind)
      expect(cutoff.re).toBeCloseTo(-0.5, 12)
      expect(cutoff.im).toBeCloseTo(0, 12)
    }

    const low = lr24Transfer(50, 100, 'lowpass')
    const high = lr24Transfer(50, 100, 'highpass')
    expect(Math.hypot(low.re, low.im)).toBeCloseTo(16 / 17, 12)
    const expectedPhase = -2 * Math.atan((Math.SQRT2 * 0.5) / (1 - 0.5 ** 2))
    expect(Math.atan2(low.im, low.re)).toBeCloseTo(expectedPhase, 12)
    expect(Math.hypot(high.re, high.im)).toBeCloseTo(1 / 17, 12)
    expect(Math.atan2(high.im, high.re)).toBeCloseTo(expectedPhase, 12)
    expect(lr24AttenuationDb(50, 100, 'highpass')).toBeCloseTo(
      20 * Math.log10(1 / 17),
      12,
    )
    expect(lr24AttenuationDb(50, 100, 'lowpass')).toBeCloseTo(
      20 * Math.log10(16 / 17),
      12,
    )
  })

  it('composes HPF, LPF, gain, and delay as complex voltage transfer', () => {
    const transfer = composeFilters(100, {
      highpassHz: 100,
      lowpassHz: 100,
      gainDb: 6.020599913279624,
      delaySeconds: 0.0025,
    })
    expect(transfer.re).toBeCloseTo(0, 12)
    expect(transfer.im).toBeCloseTo(-0.5, 12)
  })

  it('rejects invalid frequencies, cutoffs, gain, and delay', () => {
    expect(() => lr24Transfer(0, 20, 'highpass')).toThrow()
    expect(() => lr24Transfer(20, Infinity, 'lowpass')).toThrow()
    expect(() => composeFilters(20, { highpassHz: -1 })).toThrow()
    expect(() => composeFilters(20, { gainDb: NaN })).toThrow()
    expect(() => composeFilters(20, { gainDb: 8000 })).toThrow(/numeric range/)
    expect(composeFilters(Number.MAX_VALUE)).toEqual({ re: 1, im: 0 })
    expect(() => composeFilters(20, { delaySeconds: -1 })).toThrow()
    expect(() => lr24Transfer(20, 10, 'bandpass' as 'lowpass')).toThrow()
  })

  it('keeps extreme finite ratios inside the supported numeric range', () => {
    const low = lr24Transfer(Number.MAX_VALUE, Number.MIN_VALUE, 'lowpass')
    const high = lr24Transfer(Number.MAX_VALUE, Number.MIN_VALUE, 'highpass')
    expect(low).toEqual({ re: 0, im: 0 })
    expect(high.re).toBeCloseTo(1)
    expect(high.im).toBeCloseTo(0)
  })
})
import * as digital from './index.js'
import { circuitFixture } from './testFixtures.js'

it('evaluates digital peaking and shelf gains and composes them at an explicit sample rate', () => {
  const peak = { kind: 'peaking' as const, frequencyHz: 80, gainDb: 6, q: 3 }
  const low = { kind: 'low-shelf' as const, frequencyHz: 80, gainDb: 12, slope: 1 }
  const high = { ...low, kind: 'high-shelf' as const }
  const rate = 48000
  for (const stage of [peak, low, high]) {
    const b = digital.designBiquad(stage, rate)
    const atCorner = digital.biquadTransfer(80, rate, b)
    expect(20 * Math.log10(digital.magnitude(atCorner))).toBeCloseTo(6, 8)
  }
  const chain = { digital: { sampleRateHz: rate, stages: [peak, high] } }
  expect(digital.magnitude(digital.composeFilters(80, chain))).toBeCloseTo(10 ** (12 / 20), 8)
  expect(digital.magnitude(digital.biquadTransfer(0, rate, digital.designBiquad(low, rate)))).toBeCloseTo(10 ** (12 / 20), 8)
  expect(digital.magnitude(digital.biquadTransfer(rate / 2, rate, digital.designBiquad(high, rate)))).toBeCloseTo(10 ** (12 / 20), 8)
})

it('handles imported biquads in a sweep and rejects invalid DSP inputs', () => {
  const peak = { kind: 'peaking' as const, frequencyHz: 53, gainDb: -6, q: 3 }
  const raw = { kind: 'biquad' as const, b0: 0.5, b1: 0, b2: 0, a1: 0, a2: 0 }
  const filter = { digital: { sampleRateHz: 48000, stages: [peak, raw] } }
  const result = digital.sweepCircuit(circuitFixture, { minHz: 20, maxHz: 100, relativeTolerance: 0.02, filter })
  expect(result.points.some((point) => point.frequency === 53)).toBe(true)
  expect(digital.composeFilters(53, { digital: { ...filter.digital, stages: [raw] } }).re).toBeCloseTo(0.5)
  expect(() => digital.composeFilters(24001, filter)).toThrow(/Nyquist/)
  expect(() => digital.biquadTransfer(-1, 48000, raw)).toThrow(/Nyquist/)
  expect(() => digital.designBiquad(peak, 106)).toThrow(/Nyquist/)
  expect(() => digital.designBiquad({ kind: 'low-shelf', frequencyHz: 53, gainDb: 3, slope: 2 }, 48000)).toThrow(/slope/)
  expect(() => digital.biquadTransfer(53, 48000, { ...raw, a1: 2 })).toThrow(/unit circle/)
  expect(() => digital.biquadTransfer(0, 48000, { ...raw, b0: Number.MAX_VALUE, b2: Number.MAX_VALUE })).toThrow(/numeric range/)
})
it('preserves exact DC and Nyquist biquad nulls', () => {
  const base = { kind: 'biquad' as const, b0: 1, b1: 1, b2: 0, a1: 0, a2: 0 }
  expect(digital.magnitude(digital.biquadTransfer(24_000, 48_000, base))).toBe(0)
  expect(digital.magnitude(digital.biquadTransfer(0, 48_000, { ...base, b1: -1 }))).toBe(0)
})

it('returns an accurate near-pole response or an explicit numeric-range error', () => {
  const rate = 48000
  const frequency = 2
  const pole = 1 - 2 ** -16
  const raw = { kind: 'biquad' as const, b0: 1e-5, b1: 0, b2: 0, a1: -pole, a2: 0 }
  const angle = 2 * Math.PI * frequency / rate
  const real = (1 - pole) + 2 * pole * Math.sin(angle / 2) ** 2
  const imaginary = pole * Math.sin(angle)
  const square = real ** 2 + imaginary ** 2
  const actual = digital.biquadTransfer(frequency, rate, raw)
  expect(actual.re).toBeCloseTo(raw.b0 * real / square, 13)
  expect(actual.im).toBeCloseTo(-raw.b0 * imaginary / square, 13)

  expect(() => digital.biquadTransfer(1e-100, 1e-99, raw)).toThrow(/numeric range/)
})

it('evaluates narrow bass EQ at the center and shares the angle across stages', () => {
  const peak = { kind: 'peaking' as const, frequencyHz: 20, gainDb: 6, q: 8 }
  const cut = { ...peak, gainDb: -6 }
  for (const sampleRateHz of [48_000, 96_000, 192_000]) {
    const filter = { digital: { sampleRateHz, stages: [peak] } }
    const sweep = digital.sweepCircuit(circuitFixture, { minHz: 19, maxHz: 21, filter })
    const center = sweep.points.find((p) => p.frequency === 20)!
    expect(center.splDb - digital.createCircuit(circuitFixture)(20).splDb).toBeCloseTo(6, 8)
    const unity = composeFilters(20, { digital: { sampleRateHz, stages: [peak, cut] } })
    expect(unity.re).toBeCloseTo(1, 8)
    expect(unity.im).toBeCloseTo(0, 7)
  }
})

it('distinguishes stable near-boundary coefficients from exact unit poles before cancellation', () => {
  // 1 + a2 rounds down to 1.5, but the exact sum is larger.
  const a2 = 0.5 + Number.EPSILON / 2
  const flat = { kind: 'biquad' as const, b0: 1, b1: -1.5, b2: a2, a1: -1.5, a2 }
  expect(digital.biquadTransfer(0, 48_000, flat)).toEqual({ re: 1, im: 0 })
  expect(() => digital.biquadTransfer(0, 48_000, { ...flat, b2: 0.5, a2: 0.5 })).toThrow(/unit circle/)
  expect(() => digital.biquadTransfer(0, 48_000, { ...flat, a1: 0.25, a2: -0.75 })).toThrow(/unit circle/)
  expect(() => composeFilters(2 * Number.MIN_VALUE, {
    digital: { sampleRateHz: 3 * Number.MIN_VALUE, stages: [] },
  })).toThrow(/Nyquist/)
})
