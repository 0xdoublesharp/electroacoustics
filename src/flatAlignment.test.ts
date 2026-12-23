import { expect, it } from 'vitest'
import {
  createCircuit, massControlledSplDb, passiveRadiatorFlatAlignment, passiveRadiatorMassForTuning, ventedFlatAlignment,
  ventLengthForTuning, type AlignmentLosses, type CircuitInput,
} from './index.js'
import { circuitFixture } from './testFixtures.js'

const { medium } = circuitFixture
const radiator = { movingMassKg: 0.09, complianceMPerN: 0.001, mechanicalResistanceNsPerM: 1.2, sdM2: 0.04, quantity: 2 }
const halfPower = 10 * Math.log10(2)

/** Response relative to the mass-controlled level, from the complete circuit. */
function relativeSpl(qts: number, load: Pick<CircuitInput, 'volumeM3' | 'port' | 'passiveRadiator' | 'quantity'>, losses: AlignmentLosses) {
  const input: CircuitInput = {
    ...circuitFixture, driver: { ...circuitFixture.driver, qes: 1 / (1 / qts - 1 / 8), qms: 8 },
    leakageQuality: losses.leakageQuality ?? Infinity, absorptionQuality: losses.absorptionQuality ?? Infinity, ...load,
  }
  const at = createCircuit(input)
  const reference = massControlledSplDb(input)
  return (frequency: number) => at(frequency).splDb - reference
}

function expectFlat(at: (frequency: number) => number, { f3Hz, peakDb }: { f3Hz: number; peakDb: number }) {
  expect(at(f3Hz)).toBeCloseTo(-halfPower, 8)
  // Cancelling the two leading terms leaves a deviation of order (f3/f)^6.
  const deviations = [8, 16].map((ratio) => Math.abs(at(f3Hz * ratio)))
  expect(deviations[0]).toBeLessThan(2e-4)
  expect(deviations[1]).toBeLessThan(deviations[0]! / 50 + 1e-10)
  let peak = 0
  for (let hz = f3Hz; hz < 40 * f3Hz; hz *= 1.001) {
    const level = at(hz)
    expect(level).toBeGreaterThan(-halfPower - 1e-6)
    peak = Math.max(peak, level)
  }
  expect(peakDb).toBeCloseTo(peak, 3)
}

const lossy = { leakageQuality: 7, absorptionQuality: 20, portQuality: 30 }

it.each([
  [0.01, {}], [0.2, {}], [0.3, { leakageQuality: 7 }], [0.35, lossy], [0.42, {}], [0.42, lossy], [0.5, { leakageQuality: 7 }],
])('designs a maximally flat vented box for Qts %f with losses %o', (qts, losses: AlignmentLosses) => {
  const alignment = ventedFlatAlignment({ fsHz: 25, vasM3: 0.08, qts, quantity: 2 }, losses)
  const { volumeM3, tuningHz } = alignment
  expect(alignment.alpha).toBeCloseTo(0.16 / volumeM3, 10)
  const port = { areaM2: 0.01, effectiveLengthM: ventLengthForTuning(0.01, volumeM3, tuningHz, medium.soundSpeedMps),
    quality: losses.portQuality ?? Infinity }
  expectFlat(relativeSpl(qts, { volumeM3, port, quantity: 2 }, losses), alignment)
})

it('reproduces the lossless fourth-order Butterworth alignment', () => {
  // (s² + 2 sin(π/8) s + 1)(s² + 2 sin(3π/8) s + 1) fixes Qts, α = √2, and fb = f3 = fs.
  const qts = 1 / (2 * Math.sin(Math.PI / 8) + 2 * Math.sin(3 * Math.PI / 8))
  const { alpha, tuningHz, f3Hz, peakDb } = ventedFlatAlignment({ fsHz: 40, vasM3: 0.05, qts })
  expect(alpha).toBeCloseTo(Math.SQRT2, 10)
  expect(tuningHz).toBeCloseTo(40, 9)
  expect(f3Hz).toBeCloseTo(40, 9)
  expect(peakDb).toBeCloseTo(0, 9)
})

it.each([
  [0.3, {}], [0.36, { leakageQuality: 7, absorptionQuality: 20 }], [0.45, { leakageQuality: 10 }],
])('designs a maximally flat passive-radiator box for Qts %f with losses %o', (qts, losses: AlignmentLosses) => {
  const alignment = passiveRadiatorFlatAlignment({ fsHz: 25, vasM3: 0.08, qts }, radiator, medium, losses)
  const { volumeM3, movingMassKg, addedMassKg, tuningHz } = alignment
  expect(passiveRadiatorMassForTuning(radiator, volumeM3, medium, tuningHz).movingMassKg).toBeCloseTo(movingMassKg, 12)
  expect(addedMassKg).toBe(movingMassKg - radiator.movingMassKg)
  expectFlat(relativeSpl(qts, { volumeM3, passiveRadiator: { ...radiator, movingMassKg } }, losses), alignment)
})

it('approaches the vented alignment as the radiator suspension softens', () => {
  const driver = { fsHz: 25, vasM3: 0.08, qts: 0.33 }
  const vented = ventedFlatAlignment(driver)
  const soft = passiveRadiatorFlatAlignment(driver, { ...radiator, complianceMPerN: 1e4, mechanicalResistanceNsPerM: 0 }, medium)
  expect(soft.volumeM3 / vented.volumeM3).toBeCloseTo(1, 6)
  expect(soft.tuningHz / vented.tuningHz).toBeCloseTo(1, 6)
})

it('rejects drivers and losses without an alignment', () => {
  const driver = { fsHz: 25, vasM3: 0.08, qts: 0.35 }
  for (const qts of [0.58, 2]) expect(() => ventedFlatAlignment({ ...driver, qts })).toThrow('No maximally flat')
  for (const invalid of [{ fsHz: 0 }, { vasM3: NaN }, { qts: -1 }, { quantity: 1.5 }, { quantity: 0 }])
    expect(() => ventedFlatAlignment({ ...driver, ...invalid })).toThrow(RangeError)
  // A stiff suspension puts the radiator null inside the passband. Whether a
  // sample lands in the null must not decide the outcome.
  const stiff = { movingMassKg: 0.1, sdM2: 0.05, mechanicalResistanceNsPerM: 0 }
  for (let i = 0; i < 40; i++)
    expect(() => passiveRadiatorFlatAlignment({ fsHz: 30, vasM3: 0.08, qts: 0.38 }, { ...stiff, complianceMPerN: 1e-7 * 1.06 ** i },
      { densityKgM3: 1.2041, soundSpeedMps: 343 })).toThrow('at or above cutoff')
  // Losses this heavy leave no solution near the lossless one.
  expect(() => ventedFlatAlignment({ ...driver, qts: 0.16 }, { leakageQuality: 1.7, absorptionQuality: 1.4, portQuality: 1 }))
    .toThrow('No maximally flat')
  for (const quality of [0, -1, NaN, '10', true] as number[])
    expect(() => ventedFlatAlignment(driver, { leakageQuality: quality })).toThrow('Loss Q')
  expect(() => ventedFlatAlignment({ ...driver, vasM3: 1e308, quantity: 1000 })).toThrow('numeric support')
  expect(() => passiveRadiatorFlatAlignment(driver, radiator, { ...medium, densityKgM3: 0 })).toThrow('medium')
  expect(() => passiveRadiatorFlatAlignment(driver, { ...radiator, sdM2: 0 }, medium)).toThrow(RangeError)
  // A suspension this stiff puts the radiator null inside the passband.
  expect(() => passiveRadiatorFlatAlignment(driver, { ...radiator, complianceMPerN: 1e-9 }, medium)).toThrow('above cutoff')
})

it('captures driver and medium getters once during alignment sizing', () => {
  let qtsReads = 0
  const changingDriver = { fsHz: 25, vasM3: 0.08, get qts() { return ++qtsReads === 1 ? 0.38 : 0.45 } }
  expect(ventedFlatAlignment(changingDriver)).toEqual(ventedFlatAlignment({ fsHz: 25, vasM3: 0.08, qts: 0.38 }))
  let speedReads = 0
  const changingMedium = { densityKgM3: medium.densityKgM3, get soundSpeedMps() { return ++speedReads === 1 ? 343 : 400 } }
  expect(passiveRadiatorFlatAlignment({ fsHz: 25, vasM3: 0.08, qts: 0.38 }, radiator, changingMedium))
    .toEqual(passiveRadiatorFlatAlignment({ fsHz: 25, vasM3: 0.08, qts: 0.38 }, radiator, medium))
})
