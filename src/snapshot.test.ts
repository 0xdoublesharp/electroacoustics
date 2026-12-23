import { expect, it } from 'vitest'
import {
  analyzeBandOutputLimit, boundMinimumImpedance, createCircuit, fitDriverImpedance, fitEnclosureImpedance, createDriverImpedance,
  analyzeSensitivity, ductPathImpedance, referenceResonanceHz, sweepCircuit, verifyBandOutputCertificate,
  verifyDriverImpedanceFitCertificate, verifyEnclosureImpedanceFitCertificate,
  verifyMinimumImpedanceCertificate, type CircuitInput,
} from './index.js'
import { magnitude } from './complex.js'
import { circuitFixture } from './testFixtures.js'

/** The same object with some fields moved to getters on its prototype. */
function inherit<T extends object>(own: T, fields: object): T {
  const prototype = {}
  for (const [key, value] of Object.entries(fields)) Object.defineProperty(prototype, key, { get: () => value })
  const result = Object.create(prototype)
  for (const [key, value] of Object.entries(own)) if (!(key in fields)) result[key] = value
  return result
}
const parse = (request: string) => JSON.parse(request, (_, value) => value === '+Infinity' ? Infinity : value)
const coil = { r2Ohms: 100, k2SemiHenries: 0.05 }
const plain: CircuitInput = { ...circuitFixture, quantity: 2, seriesDrivers: 2, driver: { ...circuitFixture.driver, ...coil } }
const inherited = inherit({ ...circuitFixture, driver: inherit(circuitFixture.driver, coil) }, { quantity: 2, seriesDrivers: 2 })

it('uses inherited fields in every circuit solver', () => {
  expect(createCircuit(inherited)(100)).toEqual(createCircuit(plain)(100))
  const band = { minHz: 100, maxHz: 101 }
  const bound = boundMinimumImpedance(inherited, band)
  expect(bound).toEqual(boundMinimumImpedance(plain, band))
  const lowest = magnitude(createCircuit(inherited)(101).impedanceOhms)
  expect(bound.lowerOhms!).toBeLessThanOrEqual(lowest * (1 + 1e-12))
  expect(bound.upperOhms!).toBeGreaterThan(lowest * 0.99)
  const [input] = parse(bound.certificate!.request)
  expect(input).toEqual(plain)
  expect(verifyMinimumImpedanceCertificate(input, band, bound.certificate!)).toBe(true)
  expect(createDriverImpedance(inherited.driver, inherited.medium)(80)).toEqual(createDriverImpedance(plain.driver, plain.medium)(80))
  const scenarios = [{ parameter: 'driver.r2Ohms' as const, values: [50] }]
  const sweep = { minHz: 20, maxHz: 200, points: 8 }
  expect(analyzeSensitivity(inherited, scenarios, sweep)).toEqual(analyzeSensitivity(plain, scenarios, sweep))
})

it('copies the options and nested geometry that a certificate depends on', () => {
  const section = { lengthMeters: 0.3, inletAreaSquareMeters: 0.01, outletAreaSquareMeters: 0.012, profile: 'conical' as const }
  const path = { sections: [section], count: 1, inletCorrectionMeters: 0.02, outletCorrectionMeters: 0.03 }
  const vented: CircuitInput = { ...circuitFixture, port: { quality: 40,
    ductPath: { ...path, junctionInertanceLengthsMeters: [0.01], inertanceFactor: 1.1 } } }
  const nested: CircuitInput = { ...circuitFixture, port: inherit({ quality: 40 },
    { ductPath: inherit(path, { junctionInertanceLengthsMeters: [0.01], inertanceFactor: 1.1 }) }) }
  const limits = { minHz: 40, maxHz: 60, maxAmplifierVoltageRms: 30 }
  const result = analyzeBandOutputLimit(nested, inherit(limits, { maxPortMach: 0.05 }))
  expect(result).toEqual(analyzeBandOutputLimit(vented, { ...limits, maxPortMach: 0.05 }))
  const [input, options] = parse(result.certificate!.request)
  expect(verifyBandOutputCertificate(input, options, result.certificate!)).toBe(true)
  const radiator = { movingMassKg: 0.1, complianceMPerN: 5e-4, mechanicalResistanceNsPerM: 2, sdM2: 0.05 }
  expect(createCircuit({ ...circuitFixture, passiveRadiator: inherit(radiator, { quantity: 2 }) })(40))
    .toEqual(createCircuit({ ...circuitFixture, passiveRadiator: { ...radiator, quantity: 2 } })(40))
  for (const missing of ['driver', 'medium'])
    expect(() => createCircuit({ ...circuitFixture, [missing]: undefined })).toThrow(RangeError)
})

it('binds fit certificates to inherited fields', () => {
  const at = createCircuit(plain)
  const samples = [20, 40, 80].map((frequency) => ({ frequency, impedanceOhms: at(frequency).impedanceOhms }))
  const parameters = [{ parameter: 'volumeM3' as const, min: 0.03, max: 0.12 }]
  const fit = fitEnclosureImpedance(inherited, samples, parameters, inherit({}, { tolerance: 1e-8 }))
  expect(fit.status).toBe('residual-target')
  const [input, , , options] = parse(fit.certificate!.request)
  expect(options).toEqual({ tolerance: 1e-8 })
  expect(verifyEnclosureImpedanceFitCertificate(input, samples, parameters, fit.certificate!, options)).toBe(true)

  const { driver, medium } = plain
  const condition = { kind: 'added-mass' as const, massKg: 0.02 }
  const sweep = (impedanceAt: ReturnType<typeof createDriverImpedance>) => [8, 15, 22, 27, 40, 90, 300]
    .map((frequency) => ({ frequency, impedanceOhms: impedanceAt(frequency) }))
  const request = { initial: inherited.driver, medium, freeAir: sweep(createDriverImpedance(driver, medium)),
    perturbed: { condition, samples: sweep(createDriverImpedance(driver, medium, condition)) } }
  const driverFit = fitDriverImpedance(request)
  expect(driverFit.status).toBe('residual-target')
  const [rebuilt] = parse(driverFit.certificate!.request)
  expect(rebuilt.initial).toEqual(driver)
  expect(verifyDriverImpedanceFitCertificate(rebuilt, driverFit.certificate!)).toBe(true)
})

it('binds nested inherited fields and still accepts earlier requests', () => {
  const limits = { minHz: 40, maxHz: 41, maxAmplifierVoltageRms: 10 }
  const stage = { kind: 'peaking' as const, frequencyHz: 45, q: 2, gainDb: 3 }
  const filterWith = (gainDb: number) => inherit({}, { gainDb,
    digital: inherit({ stages: [inherit(stage, { gainDb: 3 })] }, { sampleRateHz: 48000 }) })
  const { certificate } = analyzeBandOutputLimit(circuitFixture, { ...limits, filter: filterWith(6) })
  const [input, options] = parse(certificate!.request)
  expect(options.filter).toEqual({ gainDb: 6, digital: { sampleRateHz: 48000, stages: [stage] } })
  expect(verifyBandOutputCertificate(input, options, certificate!)).toBe(true)
  expect(verifyBandOutputCertificate(input, { ...limits, filter: filterWith(6 + 2 ** -50) }, certificate!)).toBe(false)

  // Through v0.2.1 the request left out inherited fields.
  const single = inherit(circuitFixture, { quantity: 1 })
  const current = { ...limits, maxAmplifierCurrentRms: 0.05 }
  const plainResult = analyzeBandOutputLimit(circuitFixture, current).certificate!
  expect(analyzeBandOutputLimit(single, current).certificate!.request).not.toBe(plainResult.request)
  expect(verifyBandOutputCertificate(single, current, plainResult)).toBe(true)
  expect(verifyBandOutputCertificate(inherit(circuitFixture, { quantity: 2 }), current, plainResult)).toBe(false)

  const at = createCircuit(circuitFixture)
  const samples = [20, 40, 80].map((frequency) => ({ frequency, impedanceOhms: at(frequency).impedanceOhms }))
  const range = { parameter: 'volumeM3' as const, min: 0.03, max: 0.12 }
  const fit = fitEnclosureImpedance(circuitFixture, samples, [range])
  expect(verifyEnclosureImpedanceFitCertificate(single, samples, [range], fit.certificate!)).toBe(true)
  const hidden = samples.map(({ frequency, impedanceOhms: { re, im } }) =>
    inherit({ frequency }, { impedanceOhms: inherit({ re }, { im }) }))
  expect(fitEnclosureImpedance(circuitFixture, hidden as never, [inherit({ parameter: range.parameter }, { min: 0.03, max: 0.12 })
    ] as never)).toMatchObject({ input: fit.input, certificate: fit.certificate })
})

it('copies inherited driver-fit bounds and conditions', () => {
  const { driver, medium } = circuitFixture
  const condition = { kind: 'added-mass' as const, massKg: 0.02 }
  const sweep = (impedanceAt: ReturnType<typeof createDriverImpedance>) => [8, 15, 22, 27, 40, 90, 300]
    .map((frequency) => ({ frequency, impedanceOhms: magnitude(impedanceAt(frequency)) }))
  const request = { initial: { ...driver, fsHz: 26 }, medium, freeAir: sweep(createDriverImpedance(driver, medium)),
    perturbed: { condition, samples: sweep(createDriverImpedance(driver, medium, condition)) }, bounds: { qes: { min: 0.2, max: 0.8 } } }
  const fit = fitDriverImpedance(request)
  const hidden = { ...request, bounds: inherit({}, { qes: inherit({ min: 0.2 }, { max: 0.8 }) }),
    perturbed: inherit({ samples: request.perturbed.samples }, { condition: inherit({ kind: condition.kind }, { massKg: 0.02 }) }) }
  expect(fitDriverImpedance(hidden as typeof request)).toEqual(fit)
  for (const broken of [{ perturbed: undefined }, { perturbed: { samples: [] } }, { freeAir: 'none' }, { freeAir: [null] }])
    expect(() => fitDriverImpedance({ ...request, ...broken } as never)).toThrow(RangeError)
  expect(fitDriverImpedance({ ...request, bounds: { qes: undefined } } as never).status).toBe('residual-target')
})

it('rejects malformed duct lists and oversized sample arrays with RangeError before copying', () => {
  const section = { lengthMeters: 0.3, inletAreaSquareMeters: 0.01, outletAreaSquareMeters: 0.01, profile: 'straight' as const }
  const duct = { sections: [section], count: 1, inletCorrectionMeters: 0.02, outletCorrectionMeters: 0.02 }
  for (const badDuct of [
    { ...duct, sections: null }, { ...duct, sections: {} }, { ...duct, sections: [null] },
    { ...duct, sections: new Array(1) },
    { ...duct, junctionInertanceLengthsMeters: 123 }, { ...duct, junctionInertanceLengthsMeters: {} },
  ]) {
    expect(() => createCircuit({ ...circuitFixture, port: { quality: 20, ductPath: badDuct as never } })).toThrow(RangeError)
    expect(() => ductPathImpedance(badDuct as never, 50, 343, 1.2)).toThrow(RangeError)
  }

  const oversized = Array.from({ length: 4096 }, (_, i) => ({ frequency: i + 1, impedanceOhms: 8 }))
  Object.defineProperty(oversized, 4096, {
    enumerable: true,
    get() { throw new Error('Should not traverse past 4096 samples') },
  })
  expect(() => fitEnclosureImpedance(circuitFixture, oversized, [{ parameter: 'volumeM3', min: 0.03, max: 0.12 }]))
    .toThrow(RangeError)
})

it('snapshots inputs once across fits, sweeps, and lazy legacy certificate checks', () => {
  const { driver, medium } = circuitFixture
  const condition = { kind: 'added-mass' as const, massKg: 0.05 }
  const freqs = [15, 25, 35, 60, 150, 500]
  const freeAir = freqs.map((frequency) => ({ frequency, impedanceOhms: createDriverImpedance(driver, medium)(frequency) }))
  const perturbed = freqs.map((frequency) => ({ frequency, impedanceOhms: createDriverImpedance(driver, medium, condition)(frequency) }))
  let mediumReads = 0
  const driverFit = fitDriverImpedance({
    initial: { ...driver, fsHz: 27 },
    get medium() {
      return ++mediumReads === 1 ? medium : { densityKgM3: 1.5, soundSpeedMps: 300 }
    },
    freeAir,
    perturbed: { condition, samples: perturbed },
  })
  expect(driverFit.status).toBe('residual-target')
  expect(Math.max(...driverFit.perturbedResiduals.map((r) => r.relativeError))).toBeLessThan(1e-7)

  const at = createCircuit(circuitFixture)
  const samples = [20, 40, 80].map((frequency) => ({ frequency, impedanceOhms: at(frequency).impedanceOhms }))
  let sampleReads = 0
  const changingSample = {
    frequency: 40,
    get impedanceOhms() { return ++sampleReads === 1 ? at(40).impedanceOhms : { re: 500, im: 0 } },
  }
  const encFit = fitEnclosureImpedance(circuitFixture, [samples[0]!, changingSample, samples[2]!],
    [{ parameter: 'volumeM3', min: 0.03, max: 0.12 }])
  expect(encFit.status).toBe('residual-target')
  expect(Math.max(...encFit.residuals.map((r) => r.relativeError))).toBeLessThan(1e-7)

  let fsReads = 0
  const changingFs: CircuitInput = {
    ...circuitFixture,
    driver: { ...driver, get fsHz() { return ++fsReads === 1 ? driver.fsHz : -driver.fsHz } },
  }
  expect(referenceResonanceHz(changingFs)).toBeGreaterThan(0)
  fsReads = 0
  expect(sweepCircuit(changingFs, { minHz: 15, maxHz: 100 }).referenceResonanceHz).toBeGreaterThan(0)

  // A throwing prototype toJSON must not break verification when the canonical request matches.
  const proto = { toJSON() { throw new Error('Legacy serialization should stay lazy') } }
  const guarded: CircuitInput = Object.assign(Object.create(proto), circuitFixture)
  const limits = { minHz: 40, maxHz: 41, maxAmplifierVoltageRms: 10 }
  const bandCert = analyzeBandOutputLimit(guarded, limits).certificate!
  expect(verifyBandOutputCertificate(guarded, limits, bandCert)).toBe(true)
  const fitCert = fitEnclosureImpedance(guarded, samples, [{ parameter: 'volumeM3', min: 0.03, max: 0.12 }]).certificate!
  expect(verifyEnclosureImpedanceFitCertificate(guarded, samples, [{ parameter: 'volumeM3', min: 0.03, max: 0.12 }], fitCert)).toBe(true)
})
