import { expect, it } from 'vitest'
import {
  analyzeBandOutputLimit, analyzeSensitivity, createCircuit, createDriverImpedance, fitDriverImpedance,
  fitEnclosureImpedance, verifyBandOutputCertificate, verifyDriverImpedanceFitCertificate,
  verifyEnclosureImpedanceFitCertificate, type Complex, type DriverImpedanceFit, type ThieleSmallDriver,
} from './index.js'
import { circuitFixture } from './testFixtures.js'

const { medium } = circuitFixture
const coil = { leHenries: 0.0002, l2Henries: 0.0011, r2Ohms: 9, k2SemiHenries: 0.09 }
const driver: ThieleSmallDriver = { ...circuitFixture.driver, ...coil }
const relativeError = (a: Complex, b: Complex) => Math.hypot(a.re - b.re, a.im - b.im) / Math.hypot(b.re, b.im)

/** Solve the branch from its voltage and currents, with the semi-inductor in polar form. */
function branchImpedance(omega: number, { l2Henries, r2Ohms, k2SemiHenries }: Partial<ThieleSmallDriver>): Complex {
  let re = 0
  let im = 0
  if (r2Ohms) re += 1 / r2Ohms
  if (l2Henries) im -= 1 / (omega * l2Henries)
  if (k2SemiHenries) {
    const size = 1 / (k2SemiHenries * Math.sqrt(omega))
    re += size * Math.cos(Math.PI / 4)
    im -= size * Math.sin(Math.PI / 4)
  }
  const angle = -Math.atan2(im, re)
  const size = 1 / Math.hypot(re, im)
  return { re: size * Math.cos(angle), im: size * Math.sin(angle) }
}

const branches: Partial<ThieleSmallDriver>[] = [
  { l2Henries: 0.0011 }, { r2Ohms: 9 }, { k2SemiHenries: 0.09 }, { l2Henries: 0.0011, r2Ohms: 9 },
  { l2Henries: 0.0011, k2SemiHenries: 0.09 }, coil,
]

it.each(branches)('adds the parallel coil branch %o in series with Le', (branch) => {
  const plain = { ...circuitFixture.driver, leHenries: 0.0002 }
  const lossy = { ...plain, ...branch }
  for (const frequency of [5, 40, 300, 5000]) {
    const extra = branchImpedance(2 * Math.PI * frequency, branch)
    const single = createDriverImpedance(plain, medium)(frequency)
    expect(relativeError(createDriverImpedance(lossy, medium)(frequency),
      { re: single.re + extra.re, im: single.im + extra.im })).toBeLessThan(1e-14)
    const cabinet = createCircuit({ ...circuitFixture, driver: plain })(frequency).impedanceOhms
    const point = createCircuit({ ...circuitFixture, driver: lossy })(frequency)
    expect(relativeError(point.impedanceOhms, { re: cabinet.re + extra.re, im: cabinet.im + extra.im })).toBeLessThan(1e-13)
    // Eddy losses raise the input power, not the copper loss.
    const current = Math.hypot(point.currentAmps.re, point.currentAmps.im)
    expect(point.coilLossWatts).toBeCloseTo(current ** 2 * driver.reOhms, 12)
    expect(point.realInputPowerWatts).toBeGreaterThanOrEqual(point.coilLossWatts)
  }
})

it('rejects invalid coil elements', () => {
  for (const key of ['l2Henries', 'r2Ohms', 'k2SemiHenries'] as const) {
    for (const value of [0, -1, NaN, Infinity]) {
      const invalid = { ...driver, [key]: value }
      expect(() => createCircuit({ ...circuitFixture, driver: invalid })).toThrow(RangeError)
      expect(() => createDriverImpedance(invalid, medium)).toThrow(RangeError)
    }
  }
})

it.each(branches)('certifies band headroom with coil branch %o', (branch) => {
  const input = { ...circuitFixture, driver: { ...circuitFixture.driver, leHenries: 0.0002, ...branch } }
  const options = { minHz: 15, maxHz: 300, xmaxMeters: 0.01, maxAmplifierCurrentRms: 5, ratedPowerWattsPerDriver: 100 }
  const band = analyzeBandOutputLimit(input, options)
  expect(band.status).toBe('resolved')
  const at = createCircuit(input)
  let ceiling = Infinity
  for (let hz = options.minHz; hz <= options.maxHz; hz += 0.05) {
    const { coneExcursionPeakM, currentAmps, coilLossWatts } = at(hz)
    ceiling = Math.min(ceiling, input.voltageRms * Math.min(options.xmaxMeters / coneExcursionPeakM,
      options.maxAmplifierCurrentRms / Math.hypot(currentAmps.re, currentAmps.im),
      Math.sqrt(options.ratedPowerWattsPerDriver / coilLossWatts)))
  }
  expect(band.safeInputVoltageRms).toBeLessThanOrEqual(ceiling)
  expect(20 * Math.log10(ceiling / band.safeInputVoltageRms!)).toBeLessThan(0.11)
  expect(verifyBandOutputCertificate(input, options, band.certificate!)).toBe(true)
  // The request binds the coil, so another driver cannot reuse the certificate.
  expect(verifyBandOutputCertificate({ ...input, driver: circuitFixture.driver }, options, band.certificate!)).toBe(false)
})

const frequencies = Array.from({ length: 48 }, (_, i) => 8 * 2 ** (i / 6))
const condition = { kind: 'added-mass', massKg: 0.08 } as const
const measure = (d: ThieleSmallDriver, loaded: boolean) => frequencies.map((frequency) =>
  ({ frequency, impedanceOhms: createDriverImpedance(d, medium, loaded ? condition : undefined)(frequency) }))

it('fits selected coil elements with the T/S parameters', () => {
  const request: DriverImpedanceFit = {
    initial: { ...driver, fsHz: 27, qes: 0.5, l2Henries: 0.0014, r2Ohms: 7, k2SemiHenries: 0.12 }, medium,
    freeAir: measure(driver, false), perturbed: { condition, samples: measure(driver, true) },
    bounds: { l2Henries: { min: 0.0003, max: 0.004 }, r2Ohms: { min: 2, max: 30 }, k2SemiHenries: { min: 0.02, max: 0.4 } },
  }
  const fit = fitDriverImpedance(request)
  expect(fit.status).toBe('residual-target')
  expect(fit.certificate!.values).toHaveLength(9)
  for (const key of ['fsHz', 'vasM3', 'qes', 'qms', 'reOhms', 'leHenries', 'l2Henries', 'r2Ohms', 'k2SemiHenries'] as const)
    expect(fit.driver[key]! / driver[key]! - 1).toBeCloseTo(0, 5)
  const certificate = JSON.parse(JSON.stringify(fit.certificate))
  expect(verifyDriverImpedanceFitCertificate(request, certificate)).toBe(true)
  expect(verifyDriverImpedanceFitCertificate({ ...request, bounds: {} }, certificate)).toBe(false)
})

it('holds unselected coil elements at their initial values', () => {
  const request: DriverImpedanceFit = {
    initial: { ...driver, fsHz: 27, k2SemiHenries: 0.12 }, medium,
    freeAir: measure(driver, false), perturbed: { condition, samples: measure(driver, true) },
    bounds: { k2SemiHenries: { min: 0.02, max: 0.4 } },
  }
  const fit = fitDriverImpedance(request)
  expect(fit.status).toBe('residual-target')
  expect(fit.driver).toMatchObject({ l2Henries: driver.l2Henries, r2Ohms: driver.r2Ohms })
  expect(fit.driver.k2SemiHenries! / driver.k2SemiHenries! - 1).toBeCloseTo(0, 5)
  expect(verifyDriverImpedanceFitCertificate(request, fit.certificate!)).toBe(true)

  const { k2SemiHenries, ...missing } = request.initial
  expect(k2SemiHenries).toBe(0.12)
  expect(() => fitDriverImpedance({ ...request, initial: missing })).toThrow('initial value')
  expect(() => fitDriverImpedance({ ...request, bounds: { k2SemiHenries: { min: 0, max: 1 } } })).toThrow(RangeError)
})

it('holds the coil fixed in enclosure fits', () => {
  const input = { ...circuitFixture, driver, leakageQuality: 9 }
  const at = createCircuit({ ...input, volumeM3: 0.06 })
  const samples = frequencies.slice(0, 24).map((frequency) => ({ frequency, impedanceOhms: at(frequency).impedanceOhms }))
  const parameters = [{ parameter: 'volumeM3' as const, min: 0.03, max: 0.12 }]
  const fit = fitEnclosureImpedance(input, samples, parameters)
  expect(fit.status).toBe('residual-target')
  expect(fit.input.volumeM3).toBeCloseTo(0.06, 8)
  expect(verifyEnclosureImpedanceFitCertificate(input, samples, parameters, fit.certificate!)).toBe(true)
})

it('varies coil elements that the baseline driver contains', () => {
  const options = { minHz: 20, maxHz: 200, points: 16 }
  const variations = [{ parameter: 'driver.k2SemiHenries' as const, values: [0.045] }]
  const result = analyzeSensitivity({ ...circuitFixture, driver }, variations, options)
  expect(result.scenarios[0]!.points[3]!.impedanceOhms).toEqual(createCircuit({ ...circuitFixture,
    driver: { ...driver, k2SemiHenries: 0.045 } })(result.scenarios[0]!.points[3]!.frequency).impedanceOhms)
  expect(() => analyzeSensitivity(circuitFixture, variations, options)).toThrow('requires that element')
})

it('rejects frequencies that would overflow a present coil element without failing absent ones', () => {
  const at = createDriverImpedance({ ...circuitFixture.driver, k2SemiHenries: 1e-154, r2Ohms: 100 }, circuitFixture.medium)
  expect(() => at(1.6e307)).toThrow('numeric support')
  for (const element of [{ k2SemiHenries: 1e308 }, { l2Henries: 1e308 }])
    expect(() => createDriverImpedance({ ...circuitFixture.driver, r2Ohms: 1e308, ...element }, circuitFixture.medium)(1))
      .toThrow('numeric support')
  const r2Only = createDriverImpedance({ ...circuitFixture.driver, leHenries: 0, r2Ohms: 10 }, circuitFixture.medium)
  expect(r2Only(2e307).re).toBeCloseTo(circuitFixture.driver.reOhms + 10, 12)
})
