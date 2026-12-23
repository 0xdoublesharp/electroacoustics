import type { CircuitInput } from './circuit.js'
import type { IntervalMath } from './interval.js'
import { coilBranch, coilBranchKeys } from './voiceCoil.js'

export interface DistributedPortIntervals<T> {
  mass: T
  /** The peak search may stop once a sound but loose bound is known to be dominated. */
  response(frequency: T): { throatFlow: T; reactance: T; peak(dominated: (bound: T) => boolean): T }
}

/** Enclose the cleared circuit equations in circuit.ts per terminal RMS volt. */
export function bandCircuit<T>(input: CircuitInput, math: IntervalMath<T>,
  distributed?: DistributedPortIntervals<T>) {
  const { exact, minus, one, pi, plus, quotient, root, square, times, zero } = math
  type Phasor = { re: T; im: T }
  const real = (re: T): Phasor => ({ re, im: zero })
  const add = (a: Phasor, b: Phasor): Phasor =>
    ({ re: plus(a.re, b.re), im: plus(a.im, b.im) })
  const mul = (a: Phasor, b: Phasor): Phasor => ({
    re: minus(times(a.re, b.re), times(a.im, b.im)),
    im: plus(times(a.re, b.im), times(a.im, b.re)),
  })
  const magnitude = (a: Phasor) => root(plus(square(a.re), square(a.im)))
  const tau = times(exact(2), pi)
  const peak = root(exact(2))
  const { driver, medium, port, passiveRadiator: radiator } = input
  const count = exact(input.quantity ?? 1)
  const series = exact(input.seriesDrivers ?? 1)
  const parallel = quotient(count, series)
  const rho = exact(medium.densityKgM3)
  const speed = exact(medium.soundSpeedMps)
  const rhoC2 = times(rho, square(speed))
  const cab = quotient(exact(input.volumeM3), rhoC2)
  const area = square(exact(driver.sdM2))
  const compliance = quotient(exact(driver.vasM3), times(rhoC2, area))
  const fs = times(tau, exact(driver.fsHz))
  const mass = quotient(one, times(square(fs), compliance))
  const resistance = quotient(times(fs, mass), exact(driver.qms))
  const re = exact(driver.reOhms)
  const le = exact(driver.leHenries)
  const currentScale = quotient(parallel, series)
  const bl2 = quotient(times(times(fs, mass), re), exact(driver.qes))
  const motorDrive = quotient(root(bl2), series)
  const coneArea = times(count, exact(driver.sdM2))
  const coupling = times(count, area)
  const branchElements = Object.fromEntries(coilBranchKeys.map((key) =>
    [key, driver[key] === undefined ? undefined : exact(driver[key])]))
  const coil = coilBranch(branchElements, { ...math, two: exact(2) })
  const electrical = (omega: T): Phasor => {
    const series = { re, im: times(omega, le) }
    if (!coil) return series
    const { conductance, susceptance } = coil(omega)
    const norm = plus(square(conductance), square(susceptance))
    return add(series, { re: quotient(conductance, norm), im: quotient(susceptance, norm) })
  }

  const portArea = port && !distributed ? exact(port.areaM2!) : zero
  const portMass = distributed?.mass ??
    (port ? quotient(times(rho, exact(port.effectiveLengthM!)), portArea) : zero)
  const radiatorArea = radiator ? times(exact(radiator.quantity ?? 1), exact(radiator.sdM2)) : zero
  const radiatorAreaTerm = radiator ? times(radiatorArea, exact(radiator.sdM2)) : zero
  const radiatorResistance = radiator ? exact(radiator.mechanicalResistanceNsPerM) : zero
  const radiatorMass = radiator ? exact(radiator.movingMassKg) : zero
  const radiatorCompliance = radiator ? exact(radiator.complianceMPerN) : zero
  const characteristic = port ? root(quotient(portMass, cab))
    : radiator ? root(quotient(radiatorMass, times(radiatorAreaTerm, cab)))
    : quotient(one, times(times(fs, cab), root(plus(one,
      quotient(times(exact(driver.vasM3), count), exact(input.volumeM3))))))
  const portResistance = port && port.quality !== Infinity
    ? quotient(quotient(portMass, root(times(portMass, cab))), exact(port.quality)) : zero
  const loss = (quality: number) => quality === Infinity ? zero : quotient(one, times(exact(quality), characteristic))
  const conductance = plus(loss(input.leakageQuality), loss(input.absorptionQuality))

  return (frequency: T) => {
    const omega = times(tau, frequency)
    const duct = distributed?.response(frequency)
    const portReactance = times(omega, portMass)
    const portNorm = plus(square(portResistance), square(portReactance))
    const yPort = duct ? real(duct.throatFlow) : port ? {
      re: quotient(portResistance, portNorm),
      im: quotient(minus(zero, portReactance), portNorm),
    } : real(zero)
    const base = { re: conductance, im: times(omega, cab) }
    const branch = duct ? { re: times(portResistance, duct.throatFlow), im: duct.reactance } : radiator ? {
      re: radiatorResistance,
      im: minus(times(omega, radiatorMass), quotient(one, times(omega, radiatorCompliance))),
    } : real(one)
    const admittance = duct ? add(mul(base, branch), yPort)
      : radiator ? add(mul(base, branch), real(radiatorAreaTerm)) : add(base, yPort)
    const mech = add(mul({
      re: resistance, im: minus(times(omega, mass), quotient(one, times(omega, compliance))),
    }, admittance), mul(real(coupling), branch))
    const denominator = magnitude(add(
      mul(electrical(omega), mech),
      mul(real(bl2), admittance),
    ))
    const coneVelocity = quotient(times(motorDrive, magnitude(admittance)), denominator)
    // The same throat-flow factor occurs in branch admittance and in the
    // throat-to-mouth ratio. Cancel it before evaluating the interior speed.
    const machFor = (speedFactor: T) => quotient(times(times(times(peak, motorDrive), coneArea), speedFactor),
      times(denominator, speed))
    return {
      excursion: quotient(times(peak, coneVelocity), omega),
      current: quotient(times(currentScale, magnitude(mech)), denominator),
      portMach: (dominated: (mach: T) => boolean) => machFor(duct
        ? duct.peak((bound) => dominated(machFor(bound)))
        : port ? quotient(magnitude(yPort), portArea) : zero),
      radiatorExcursion: radiator ? quotient(times(times(times(peak, motorDrive), coneArea), radiatorAreaTerm),
        times(times(denominator, omega), radiatorArea)) : zero,
    }
  }
}
