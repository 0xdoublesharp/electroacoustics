import { expect, it } from 'vitest'
import { createDriverImpedance, fitDriverImpedance, fitEnclosureImpedance, createCircuit, type ImpedanceSample, type ThieleSmallDriver } from './index.js'
import { studentProbability, studentQuantile95 } from './studentQuantile.js'
import { circuitFixture } from './testFixtures.js'

const { driver: base, medium } = circuitFixture
const driver: ThieleSmallDriver = { ...base, leHenries: 7e-4 }
const frequencies = Array.from({ length: 24 }, (_, i) => 10 * 1.13 ** i)
const condition = { kind: 'added-mass', massKg: 0.08 } as const

function normalNoise(seed: number) {
  let state = seed
  const uniform = () => (state = (state * 48271) % 2147483647) / 2147483647
  return () => Math.sqrt(-2 * Math.log(uniform())) * Math.cos(2 * Math.PI * uniform())
}

it('matches reference Student quantiles', () => {
  // Inverted from the regularized incomplete beta function with 25 digits.
  for (const [degrees, quantile] of [[1, 12.706204736174705], [2, 4.302652729749464], [3, 3.18244630528371],
    [4, 2.77644510519779], [5, 2.5705818356363155], [10, 2.2281388519862747], [11, 2.20098516009164],
    [90, 1.9866745407037684], [1001, 1.96233670528088]] as const)
    expect(studentQuantile95(degrees) / quantile).toBeCloseTo(1, 13)
  expect(studentProbability(0, 7)).toBe(0)
})

it('covers the true driver at the stated rate', () => {
  const noise = normalNoise(1)
  const measure = (loaded: boolean): ImpedanceSample[] => frequencies.map((frequency) => {
    const { re, im } = createDriverImpedance(driver, medium, loaded ? condition : undefined)(frequency)
    const size = 0.01 * Math.hypot(re, im)
    return { frequency, impedanceOhms: { re: re + size * noise(), im: im + size * noise() } }
  })
  const trials = 60
  const covered = new Map<string, number>()
  for (let trial = 0; trial < trials; trial++) {
    const fit = fitDriverImpedance({ initial: { ...driver, fsHz: 27 }, medium, freeAir: measure(false),
      perturbed: { condition, samples: measure(true) } })
    const { parameters, degreesOfFreedom, correlations } = fit.uncertainty!
    expect(degreesOfFreedom).toBe(4 * frequencies.length - 6)
    for (const { parameter, standardError, lower95, upper95 } of parameters) {
      expect(upper95 - lower95).toBeCloseTo(2 * studentQuantile95(degreesOfFreedom) * standardError, 12)
      const inside = driver[parameter]! >= lower95 && driver[parameter]! <= upper95
      covered.set(parameter, (covered.get(parameter) ?? 0) + Number(inside))
    }
    for (const [i, row] of correlations.entries()) for (const [j, value] of row.entries()) {
      expect(Math.abs(value)).toBeLessThanOrEqual(1 + 1e-12)
      expect(value).toBeCloseTo(correlations[j]![i]!, 12)
    }
  }
  // Five standard deviations below the nominal 95% rate.
  expect(covered.size).toBe(6)
  for (const count of covered.values()) expect(count / trials).toBeGreaterThan(0.8)
}, 20_000)

const enclosure = { ...circuitFixture, driver, leakageQuality: 9 }
const sampled = (count: number, scale = 1) => {
  const at = createCircuit({ ...enclosure, volumeM3: 0.06 })
  return frequencies.slice(0, count).map((frequency, i) => {
    const { re, im } = at(frequency).impedanceOhms
    return { frequency, impedanceOhms: scale * Math.hypot(re, im) * (1 + 0.01 * Math.sin(7 * i)) }
  })
}
const volume = { parameter: 'volumeM3' as const, min: 0.03, max: 0.12 }

it('agrees with the one-parameter least-squares formula', () => {
  const samples = sampled(12)
  const fit = fitEnclosureImpedance(enclosure, samples, [volume])
  const errors = (volumeM3: number) => {
    const at = createCircuit({ ...enclosure, volumeM3 })
    return samples.map(({ frequency, impedanceOhms }) => {
      const { re, im } = at(frequency).impedanceOhms
      return Math.hypot(re, im) / impedanceOhms - 1
    })
  }
  const step = 1e-6
  const [low, middle, high] = [-step, 0, step].map((delta) => errors(fit.input.volumeM3 + delta)) as [number[], number[], number[]]
  const slope = high.map((value, i) => (value - low[i]!) / (2 * step))
  const energy = (values: number[]) => values.reduce((sum, value) => sum + value ** 2, 0)
  const expected = Math.sqrt(energy(middle) / 11 / energy(slope))
  expect(fit.uncertainty).toMatchObject({ degreesOfFreedom: 11, correlations: [[1]] })
  expect(fit.uncertainty!.parameters[0]!.standardError / expected).toBeCloseTo(1, 6)
})

it('holds parameters on a bound and omits undefined uncertainty', () => {
  const samples = sampled(12)
  const bounded = [{ parameter: 'leakageQuality' as const, min: 9, max: 40 }, { ...volume, max: 0.05, min: 0.03 }]
  const start = { ...enclosure, volumeM3: 0.045 }
  const fit = fitEnclosureImpedance(start, samples, bounded)
  expect(fit.activeBounds).toContainEqual({ parameter: 'volumeM3', bound: 'max' })
  expect(fit.uncertainty?.parameters.map(({ parameter }) => parameter) ?? []).not.toContain('volumeM3')
  const pinned = fitEnclosureImpedance(start, samples, [bounded[1]!])
  expect(pinned.status).toBe('bound-constrained')
  expect(pinned.uncertainty).toBeNull()

  const high = createCircuit(enclosure)
  const weak = [1e7, 2e7].map((frequency) => ({ frequency, impedanceOhms: high(frequency).impedanceOhms }))
  const poor = fitEnclosureImpedance(enclosure, weak, [volume])
  expect(poor.status).toBe('poorly-identified')
  expect(poor.uncertainty).toBeNull()

  // Extreme residuals with extreme bounds can overflow the linearized standard error.
  const huge = [30, 5000].map((frequency, i) => ({
    frequency,
    impedanceOhms: Math.hypot(high(frequency).impedanceOhms.re, high(frequency).impedanceOhms.im) *
      (i === 1 ? 1e-22 : 1),
  }))
  const overflow = fitEnclosureImpedance(enclosure, huge, [{ parameter: 'volumeM3', min: 0.01, max: 1e308 }],
    { maxIterations: 5, maxRefinementSteps: 0 })
  expect(overflow.uncertainty).toBeNull()
})
