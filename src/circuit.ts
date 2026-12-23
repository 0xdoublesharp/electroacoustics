import { pressureSplDb } from './pressure.js'
import {
  add,
  c,
  div,
  isFinitePhasor,
  magnitude,
  mul,
  reciprocal,
  type Complex,
} from './complex.js'
import {
  ductPathEquivalentLength,
  ductPathImpedance,
  peakVelocityForTransfer,
  type DuctPath,
} from './ductAcoustics.js'
import { passiveRadiatorTuningHz, radiatorParameters, type PassiveRadiator } from './passiveRadiator.js'
import { driverMotor } from './driverMotor.js'
import { snapshotCircuit, snapshotDriver } from './snapshot.js'
import { validCoil, voiceCoilImpedance } from './voiceCoil.js'

export interface ThieleSmallDriver {
  fsHz: number
  vasM3: number
  qes: number
  qms: number
  reOhms: number
  leHenries: number
  sdM2: number
  /** Optional lossy coil branch in series with leHenries. The elements present
   * are in parallel: an inductance, a resistance, and a semi-inductance with
   * impedance K√(jω), where K is in Ω·s^½.
   */
  l2Henries?: number
  r2Ohms?: number
  k2SemiHenries?: number
}
export interface CircuitInput {
  driver: ThieleSmallDriver
  /** Acoustic compliance volume, including any caller-selected fill multiplier. */
  volumeM3: number
  /** RMS voltage at the amplifier terminals. */
  voltageRms: number
  quantity?: number
  /** Identical drivers per series string. Must divide quantity. Default parallel. */
  seriesDrivers?: number
  medium: { densityKgM3: number; soundSpeedMps: number }
  /** Positive finite Q or Infinity to remove the loss branch. */
  leakageQuality: number
  absorptionQuality: number
  /** Omit for sealed. A duct path supersedes lumped area and effective length. */
  port?: {
    areaM2?: number
    effectiveLengthM?: number
    quality: number
    ductPath?: DuctPath
  }
  /** Identical passive radiators in the cavity. Mutually exclusive with a port. */
  passiveRadiator?: PassiveRadiator
  distanceM?: number
  /** Defaults to 2 pi half-space; 4 pi represents a free-field monopole. */
  radiationSolidAngle?: number
}
export interface CircuitPoint {
  frequency: number
  /** Complex electrical impedance and current at amplifier terminals. */
  impedanceOhms: Complex
  currentAmps: Complex
  /** Outward front cone and mouth flows in RMS m³/s. Pressure also includes leakage flow. */
  coneVolumeVelocityM3s: Complex
  mouthVolumeVelocityM3s: Complex
  radiatorVolumeVelocityM3s?: Complex
  radiatorExcursionPeakM?: number
  /** Source pressure at the reference distance, without propagation delay. RMS Pa. */
  pressurePa: Complex
  splDb: number
  coneExcursionPeakM: number
  portVelocityPeakMps: number
  portMach: number
  /** Total real electrical input power for the complete array. */
  realInputPowerWatts: number
  /** Total copper I²Re loss across all drivers in the array. */
  coilLossWatts: number
}
const positive = (n: number) => Number.isFinite(n) && n > 0
const quality = (n: number) => positive(n) || n === Infinity

/** Low-frequency, linear, identical-driver shared-cavity circuit.
 * Snapshot ownership prevents later caller mutations changing a sweep.
 * Density and sound speed describe the T/S reference medium as well as the box.
 * No thermal compression, panel radiation, diffraction or propagation is fitted.
 */
export function createCircuit(
  source: CircuitInput,
): (frequencyHz: number) => CircuitPoint {
  return prepareCircuit(source).pointAt
}

/** Fitting needs the electrical solve without radiation or spatial peak searches. */
export function createCircuitImpedance(source: CircuitInput): (frequencyHz: number) => Complex {
  const { electrical } = prepareCircuit(source)
  return (frequency) => electrical(frequency).impedance
}

/** Validate driver, medium, drive, wiring, and radiation parameters shared with massControlledSplDb. */
export function validateCircuitCore(source: CircuitInput) {
  const driver = snapshotDriver(source.driver)
  const { densityKgM3, soundSpeedMps } = Object(source.medium) as CircuitInput['medium']
  const medium = { densityKgM3, soundSpeedMps }
  const voltageRms = source.voltageRms
  const quantity = source.quantity ?? 1
  const series = source.seriesDrivers ?? 1
  const parallel = quantity / series
  const distance = source.distanceM ?? 1
  const solidAngle = source.radiationSolidAngle ?? 2 * Math.PI
  if (
    ![
      driver.fsHz,
      driver.vasM3,
      driver.qes,
      driver.qms,
      driver.reOhms,
      driver.sdM2,
      voltageRms,
      medium.densityKgM3,
      medium.soundSpeedMps,
      distance,
      solidAngle,
    ].every(positive) ||
    !validCoil(driver) ||
    !Number.isSafeInteger(quantity) ||
    quantity < 1 ||
    !Number.isSafeInteger(series) ||
    series < 1 ||
    !Number.isInteger(parallel)
  ) {
    throw new RangeError(
      'Circuit requires finite positive SI parameters, nonnegative series inductance, valid wiring and positive loss Q (or Infinity)',
    )
  }
  return { driver, medium, voltageRms, quantity, series, parallel, distance, solidAngle }
}

function prepareCircuit(source: CircuitInput) {
  const input = snapshotCircuit(source)
  const { driver, medium, voltageRms, quantity, series, parallel, distance, solidAngle } =
    validateCircuitCore(input)
  const { volumeM3 } = input
  if (
    !positive(volumeM3) ||
    !quality(input.leakageQuality) ||
    !quality(input.absorptionQuality)
  ) {
    throw new RangeError(
      'Circuit requires finite positive SI parameters, nonnegative series inductance, valid wiring and positive loss Q (or Infinity)',
    )
  }
  const port = input.port
  const radiator = input.passiveRadiator
  if (port && radiator) throw new RangeError('Choose a vent or passive radiators')
  const radiatorModel = radiator ? radiatorParameters(radiator) : undefined
  if (
    port &&
    (!quality(port.quality) ||
      (!port.ductPath &&
        (!positive(port.areaM2 ?? NaN) ||
          !positive(port.effectiveLengthM ?? NaN))))
  )
    throw new RangeError(
      'Port requires positive area, effective length and loss Q (or Infinity)',
    )
  const rho = medium.densityKgM3,
    speed = medium.soundSpeedMps
  const { cms, mms, rms, blSquared } = driverMotor(driver, medium)
  const bl = Math.sqrt(blSquared)
  const cab = volumeM3 / (rho * speed ** 2)
  const path = port?.ductPath
  const length = path
    ? ductPathEquivalentLength(path)
    : (port?.effectiveLengthM ?? 0)
  const area = path
    ? path.sections[0]!.inletAreaSquareMeters * path.count
    : (port?.areaM2 ?? 0)
  const mass = port ? (rho * length) / area : 0
  const omega0 = port
    ? 1 / Math.sqrt(mass * cab)
    : radiator ? 2 * Math.PI * passiveRadiatorTuningHz(radiator, volumeM3, medium) : 2 *
      Math.PI *
      driver.fsHz *
      Math.sqrt(1 + (driver.vasM3 * quantity) / volumeM3)
  const characteristic = port ? Math.sqrt(mass / cab) : radiator && radiatorModel
    ? Math.sqrt(radiator.movingMassKg / radiatorModel.areaTerm / cab) : 1 / (omega0 * cab)
  const portResistance = port ? (omega0 * mass) / port.quality : 0
  const leakAdmittance = 1 / (input.leakageQuality * characteristic)
  const lossAdmittance =
    leakAdmittance + 1 / (input.absorptionQuality * characteristic)
  if (![cms, mms, rms, blSquared, cab, omega0, characteristic].every(positive))
    throw new RangeError('Circuit parameters exceed finite numerical support')

  const drive = (voltageRms * bl) / series
  const coilImpedance = voiceCoilImpedance(driver)
  function electrical(frequency: number) {
    if (!positive(frequency))
      throw new RangeError('Frequency must be finite and positive')
    const omega = 2 * Math.PI * frequency
    if (!Number.isFinite(omega))
      throw new RangeError('Circuit evaluation exceeds finite numerical support')
    const duct = path
      ? ductPathImpedance(path, frequency, speed, rho, portResistance)
      : undefined
    const yPort = port
      ? reciprocal(duct?.impedance ?? c(portResistance, omega * mass))
      : c(0)
    const baseAdmittance = add(add(c(0, omega * cab), yPort), c(lossAdmittance))
    // Clear the radiator impedance too, so a lossless free radiator resonance
    // does not form an infinite intermediate admittance.
    const radiatorImpedance = radiator && radiatorModel
      ? c(radiator.mechanicalResistanceNsPerM, omega * radiator.movingMassKg - radiatorModel.stiffness / omega)
      : c(1)
    const yTotal = radiatorModel
      ? add(mul(baseAdmittance, radiatorImpedance), c(radiatorModel.areaTerm))
      : baseAdmittance
    // Multiply the mechanical equation through by cavity admittance. At
    // exact lossless tuning yTotal=0: cone motion vanishes but mouth flow and
    // current remain finite. Forming 1/yTotal first would lose that limit.
    const mechanicalNumerator = add(
      mul(c(rms, omega * mms - 1 / (omega * cms)), yTotal),
      mul(c(quantity * driver.sdM2 ** 2), radiatorImpedance),
    )
    const zElectrical = coilImpedance(omega)
    const denominator = add(
      mul(zElectrical, mechanicalNumerator),
      mul(c(blSquared), yTotal),
    )
    const current = div(
      mul(c((voltageRms * parallel) / series), mechanicalNumerator),
      denominator,
    )
    const impedance = div(c(voltageRms), current)
    return { omega, duct, yPort, radiatorImpedance, yTotal, denominator, current, impedance }
  }

  function pointAt(frequency: number): CircuitPoint {
    const { omega, duct, yPort, radiatorImpedance, yTotal, denominator, current, impedance } = electrical(frequency)
    const velocity = div(mul(c(drive), yTotal), denominator)
    const coneFlow = mul(velocity, c(driver.sdM2 * quantity))
    const throatFlow = port
      ? div(mul(c(drive * driver.sdM2 * quantity), yPort), denominator)
      : c(0)
    const mouthFlow = mul(
      duct ? mul(throatFlow, duct.mouthFlowRatio) : throatFlow,
      c(-1),
    )
    // Leaks vent to the room and radiate (Small 1973: U0 = UD + UP + UL);
    // absorption stays inside the cavity.
    const leakFlow = leakAdmittance === 0
      ? c(0)
      : div(mul(c(-drive * driver.sdM2 * quantity * leakAdmittance), radiatorImpedance), denominator)
    const radiatorFlow = radiatorModel ? div(c(-drive * driver.sdM2 * quantity * radiatorModel.areaTerm), denominator) : c(0)
    const radiatorTravel = radiator && radiatorModel
      ? (Math.SQRT2 * magnitude(radiatorFlow)) / (omega * radiator.sdM2 * radiatorModel.quantity) : 0
    const pressure = mul(
      add(add(add(coneFlow, mouthFlow), leakFlow), radiatorFlow),
      c(0, (rho * omega) / (solidAngle * distance)),
    )
    const portVelocity = !port
      ? 0
      : Math.SQRT2 *
        magnitude(throatFlow) *
        (path && duct
          ? peakVelocityForTransfer(path, frequency, speed, rho, duct)
          : 1 / area)
    const result = {
      frequency,
      impedanceOhms: impedance,
      currentAmps: current,
      coneVolumeVelocityM3s: coneFlow,
      mouthVolumeVelocityM3s: mouthFlow,
      ...(radiator ? { radiatorVolumeVelocityM3s: radiatorFlow, radiatorExcursionPeakM: radiatorTravel } : {}),
      pressurePa: pressure,
      splDb: pressureSplDb(pressure),
      coneExcursionPeakM: (Math.SQRT2 * magnitude(velocity)) / omega,
      portVelocityPeakMps: portVelocity,
      portMach: portVelocity / speed,
      realInputPowerWatts: voltageRms * current.re,
      coilLossWatts:
        (magnitude(current) / parallel) ** 2 * driver.reOhms * quantity,
    }
    if (
      ![impedance, current, coneFlow, mouthFlow, radiatorFlow, pressure].every(isFinitePhasor) ||
      ![
        radiatorTravel,
        result.splDb,
        result.coneExcursionPeakM,
        portVelocity,
        result.portMach,
        result.realInputPowerWatts,
        result.coilLossWatts,
      ].every(Number.isFinite)
    )
      throw new RangeError(
        'Circuit evaluation exceeds finite numerical support',
      )
    return result
  }
  return { electrical, pointAt }
}
