import { expect, it } from 'vitest'
import * as api from './index.js'
import { circuitFixture } from './testFixtures.js'

it('summarizes explicit and band-peak references on an irregular grid', () => {
  const points = [20, 30, 45, 60, 80].map((frequency, index) => ({
    frequency,
    splDb: [70, 80, 84, 86, 85][index]!,
    impedanceOhms: api.c(index === 2 ? 3 : 5, index === 2 ? 4 : 3),
    pressurePa: api.c(Math.cos(-2 * Math.PI * frequency * 0.012),
      Math.sin(-2 * Math.PI * frequency * 0.012)),
  }))
  const result = api.summarizeResponse(points, {
    band: { minHz: 30, maxHz: 80 }, reference: { kind: 'band-peak' },
  })
  expect(result.referenceSplDb).toBe(86)
  expect(result.f3Hz).toBeCloseTo(41.25)
  expect(result.f6Hz).toBe(30)
  expect(result.f10Hz).toBe(26)
  expect(result.rippleDb).toBe(6)
  expect(result.minimumImpedance).toEqual({ value: 5, frequency: 45 })
  expect(result.maxGroupDelayMs).toBeCloseTo(12, 10)
  expect(api.summarizeResponse(points, { reference: { kind: 'explicit', splDb: 100 } }).f3Hz).toBeNull()
})

it('keeps group delay accurate when a reserved band edge coincides with vent tuning', () => {
  const box = {
    ...circuitFixture, driver: { ...circuitFixture.driver, leHenries: 0.0007 },
    leakageQuality: 15, absorptionQuality: 30,
    port: { areaM2: 0.012, effectiveLengthM: api.ventLengthForTuning(0.012, 0.07, 27, 343), quality: 7 },
  }
  const { points } = api.sweepCircuit(box, { minHz: 12, maxHz: 130, reservedLandmarksHz: [27, 120] })
  expect(points.filter((p) => Math.abs(p.frequency - 27) < 1e-12).map(p => p.frequency)).toEqual([27])
  const summary = api.summarizeResponse(points, {
    band: { minHz: 27, maxHz: 120 }, reference: { kind: 'band-peak' },
  })
  // At the band maximum, differentiate phase using the complex pressure
  // ratio across an independent, symmetric pair of frequency samples.
  const at = api.createCircuit(box)
  const h = 0.0001
  const ratio = api.div(at(27 - h).pressurePa, at(27 + h).pressurePa)
  const expected = 1000 * Math.atan2(ratio.im, ratio.re) / (4 * Math.PI * h)
  expect(summary.maxGroupDelayMs).toBeCloseTo(expected, 3)
})

it('keeps group delay accurate when a solved duct tuning lands beside the requested frequency', () => {
  const ductPath: api.DuctPath = {
    count: 1, inletCorrectionMeters: 0, outletCorrectionMeters: 0.03,
    sections: [
      { profile: 'conical', lengthMeters: 0.01, inletAreaSquareMeters: 0.003, outletAreaSquareMeters: 0.046 },
      { profile: 'conical', lengthMeters: 1, inletAreaSquareMeters: 0.046, outletAreaSquareMeters: 0.025 },
    ],
  }
  const box = {
    ...circuitFixture, volumeM3: api.ductVolumeForTuning(ductPath, 28, 343),
    leakageQuality: 15, absorptionQuality: 30, port: { ductPath, quality: 7 },
  }
  // The solved resonance can round to a separate sample about 6e-14 Hz away.
  // Add an explicit neighbor so the case does not depend on its last bits.
  const { points } = api.sweepCircuit(box, {
    minHz: 12, maxHz: 130, reservedLandmarksHz: [28], landmarksHz: [28 * (1 + 1e-14)],
  })
  const at = api.createCircuit(box)
  const h = 0.0001
  const ratio = api.div(at(28 - h).pressurePa, at(28 + h).pressurePa)
  const expected = 1000 * Math.atan2(ratio.im, ratio.re) / (4 * Math.PI * h)
  const delays = api.responseGroupDelayMs(points)
  const nearby = delays.filter((_, i) => Math.abs(points[i]!.frequency - 28) < 1e-9)
  expect(nearby.length).toBeGreaterThan(1)
  for (const delay of nearby) expect(Math.abs(delay! - expected)).toBeLessThan(0.05)
})

it('uses the direct slope of closely spaced samples when no outer slope exists', () => {
  const points = [1, 1 + 1e-10, 1 + 2e-10].map(frequency => ({
    frequency, pressurePa: api.c(Math.cos(frequency), -Math.sin(frequency)),
  }))
  for (const delay of api.responseGroupDelayMs(points)) expect(delay).toBeCloseTo(1000 / (2 * Math.PI), 2)
})

it('shares resolvable slopes across adjacent boundaries without crossing pressure nulls', () => {
  const next = 1 + Number.EPSILON
  const points = [0.5, 1, next, next + Number.EPSILON, 2].map(frequency => ({
    frequency, pressurePa: api.c(Math.cos(frequency), -Math.sin(frequency)),
  }))
  for (const group of [points, points.slice(1), points.slice(0, -1)]) {
    const delays = api.responseGroupDelayMs(group)
    expect(delays).toHaveLength(group.length)
    for (const delay of delays) expect(delay).toBeCloseTo(1000 / (2 * Math.PI), 10)
  }
  const isolated = [...points.slice(1, 4), { frequency: 1.5, pressurePa: api.c(0) }, points[4]!]
  expect(api.responseGroupDelayMs(isolated)).toEqual([null, null, null, null, null])
  const quarterTurn = [{ frequency: 1, pressurePa: api.c(1) }, { frequency: next, pressurePa: api.c(0, -1) }]
  expect(api.responseGroupDelayMs(quarterTurn)[0]! * Number.EPSILON).toBeCloseTo(250, 10)
})

it('scales the mass-controlled reference with wiring, distance and radiation convention', () => {
  const baseline = api.massControlledSplDb(circuitFixture)
  const changed = api.massControlledSplDb({ ...circuitFixture, quantity: 2, seriesDrivers: 2,
    distanceM: 2, radiationSolidAngle: 4 * Math.PI })
  expect(changed - baseline).toBeCloseTo(-20 * Math.log10(4), 10)
  expect(() => api.massControlledSplDb({ ...circuitFixture, voltageRms: 0 })).toThrow(RangeError)
  expect(() => api.massControlledSplDb({ ...circuitFixture, distanceM: 0 })).toThrow(RangeError)
  expect(() => api.massControlledSplDb({ ...circuitFixture, voltageRms: 1e300, distanceM: 1e-300 })).toThrow(/pressure/)
  for (const invalid of [
    { driver: { ...circuitFixture.driver, fsHz: -25, qes: -0.45 } },
    { voltageRms: -2.83, driver: { ...circuitFixture.driver, sdM2: -0.05 } },
    { distanceM: -1, radiationSolidAngle: -2 * Math.PI },
    { quantity: 1.5 },
    { quantity: 2, seriesDrivers: 3 },
    { driver: { ...circuitFixture.driver, qms: -8, leHenries: -0.001 } },
  ])
    expect(() => api.massControlledSplDb({ ...circuitFixture, ...invalid })).toThrow(RangeError)
})

it('keeps exact pressure nulls out of group delay and validates sample and band inputs', () => {
  const points = [20, 40, 60].map((frequency, index) => ({ frequency,
    pressurePa: api.c(index === 1 ? 1 : 0), splDb: 80, impedanceOhms: api.c(6) }))
  expect(api.responseGroupDelayMs(points)).toEqual([null, null, null])
  const options = { reference: { kind: 'band-peak' as const } }
  expect(api.summarizeResponse(points, options).maxGroupDelayMs).toBeNull()
  expect(() => api.summarizeResponse([], options)).toThrow(/Invalid response band/)
  expect(() => api.summarizeResponse(points, { ...options, band: { minHz: 21, maxHz: 22 } })).toThrow(/no samples/)
  expect(() => api.summarizeResponse(points, { reference: { kind: 'explicit', splDb: NaN } })).toThrow(/reference/)
  expect(() => api.summarizeResponse(points, { reference: { kind: 'explcit' as 'explicit', splDb: 90 } })).toThrow(/reference/)
  expect(() => api.summarizeResponse(points, { reference: undefined! })).toThrow(/reference/)
  expect(() => api.responseGroupDelayMs([points[0]!, points[0]!])).toThrow(/increasing/)
  expect(() => api.summarizeResponse([{ ...points[0]!, splDb: NaN }], options)).toThrow(/sample/)
})

it('weights slopes without overflowing and rejects unrepresentable group delays', () => {
  const points = [
    { frequency: 1, pressurePa: api.c(1) },
    { frequency: 2, pressurePa: api.c(0, -1) },
    { frequency: 1e308, pressurePa: api.c(0, -1) },
  ]
  // A quarter turn in one Hz gives 250 ms. The far interval has negligible weight.
  expect(api.responseGroupDelayMs(points)[1]).toBeCloseTo(250, 10)
  const middle = 3 * 2 ** 970
  const wide = [points[0]!, { ...points[1]!, frequency: middle }, { ...points[2]!, frequency: Number.MAX_VALUE }]
  expect(api.responseGroupDelayMs(wide)[1]! * middle).toBeCloseTo(250, 10)
  expect(() => api.responseGroupDelayMs(points.map((p, i) => ({
    ...p, frequency: (i + 1) * Number.MIN_VALUE,
  })))).toThrow(/numeric range/)
})

it('handles a large out-of-band crossing and rejects nonfinite in-band ripple', () => {
  const points = [-1e308, 1e308, 3].map((splDb, i) => ({
    frequency: i + 1, splDb, pressurePa: api.c(1), impedanceOhms: api.c(1),
  }))
  const reference = { kind: 'band-peak' as const }
  expect(api.summarizeResponse(points, { reference, band: { minHz: 3, maxHz: 3 } }).f3Hz).toBe(1.5)
  expect(() => api.summarizeResponse(points, { reference })).toThrow(/ripple/)
})
