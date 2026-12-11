import {
  inRange, junctionLength, peakVelocityBounds, rawEquivalentLength, tuningBounds,
  validateAcoustic, validateDuctPath, validateDuctTuning,
  type DuctBound, type DuctBoundOptions, type DuctPeakVelocityCertificate, type DuctTuningCertificate,
} from './ductBounds.js'
export { verifyDuctPeakVelocityCertificate, verifyDuctTuningCertificate } from './ductBounds.js'
export type { DuctBound, DuctBoundOptions, DuctPeakVelocityCertificate, DuctTuningCertificate } from './ductBounds.js'

/** One-dimensional, rigid-wall, lossless Webster duct sections. */
export interface DuctSection {
  lengthMeters: number
  inletAreaSquareMeters: number
  outletAreaSquareMeters: number
  profile: 'straight' | 'conical' | 'exponential'
}
export interface DuctPath {
  sections: DuctSection[]
  count: number
  inletCorrectionMeters: number
  outletCorrectionMeters: number
  /** Signed lumped inertance lengths (junctions, mutual coupling, cavity),
   * referenced to the inlet (throat) area and lumped at the inlet. Negative
   * values (e.g. a mitred bend) are allowed while the path's total effective
   * inertance stays positive. Absent = none. */
  junctionInertanceLengthsMeters?: number[]
  /** Reactive boundary-layer factors (Stinson 1991 thin-layer asymptote):
   * the sections' effective density is rho*inertanceFactor and their
   * compliance per length is scaled by complianceFactor. End corrections are
   * radiation masses and are not scaled. Absent = 1 (lossless rigid duct). */
  inertanceFactor?: number
  complianceFactor?: number
}

function finiteResult(...values: number[]) {
  if (!values.every(Number.isFinite))
    throw new RangeError('Duct geometry exceeds finite numerical support')
}
/** Inlet-area-referenced inertance length, per duct; count does not change length. */
export function ductPathEquivalentLength(path: DuctPath): number {
  validateDuctPath(path)
  return rawEquivalentLength(path)
}
// [p_in,U_in] = [a,j*b;j*c,d] [p_out,U_out], with exp(j*omega*t).
// Webster: p'' + (S'/S)p' + k²p=0; y=sqrt(S)*p reduces it to
// y'' + [k²-(sqrt(S))''/sqrt(S)]y=0. The potential is zero for
// conical sections and constant for exponential sections, so these are exact
// section matrices, including below exponential cutoff. Reference:
// https://www.dsprelated.com/freebooks/pasp/Non_Cylindrical_Acoustic_Tubes.html
function sectionMatrix(
  s: DuctSection,
  omega: number,
  k: number,
  density: number,
) {
  const ratio = Math.sqrt(s.outletAreaSquareMeters / s.inletAreaSquareMeters)
  const g0 =
    s.profile === 'exponential'
      ? Math.log(ratio) / s.lengthMeters
      : (ratio - 1) / s.lengthMeters
  const g1 = s.profile === 'exponential' ? g0 : g0 / ratio
  const q2 = k * k - (s.profile === 'exponential' ? g0 * g0 : 0)
  const q = Math.sqrt(Math.abs(q2))
  const phase = q * s.lengthMeters
  const cosine = q2 >= 0 ? Math.cos(phase) : Math.cosh(phase)
  const sineOverQ =
    q === 0
      ? s.lengthMeters
      : (q2 >= 0 ? Math.sin(phase) : Math.sinh(phase)) / q
  const area = Math.sqrt(s.inletAreaSquareMeters * s.outletAreaSquareMeters)
  const sa = ratio * (cosine - g1 * sineOverQ)
  const sb = ((omega * density) / area) * sineOverQ
  const sc =
    (area / (omega * density)) *
    ((q2 + g0 * g1) * sineOverQ + (g1 - g0) * cosine)
  const sd = (cosine + g0 * sineOverQ) / ratio
  return { a: sa, b: sb, c: sc, d: sd }
}

/** Sections see rho*Fi and wavenumber k*sqrt(Fi*Fc); identity when absent. */
function sectionMedium(
  path: DuctPath,
  omega: number,
  speed: number,
  density: number,
) {
  const k = omega / speed
  if (path.inertanceFactor === undefined && path.complianceFactor === undefined)
    return { k, sectionDensity: density }
  const fi = path.inertanceFactor ?? 1,
    fc = path.complianceFactor ?? 1
  return { k: k * Math.sqrt(fi * fc), sectionDensity: density * fi }
}

function terms(
  path: DuctPath,
  frequency: number,
  speed: number,
  density: number,
) {
  const omega = 2 * Math.PI * frequency
  const { k, sectionDensity } = sectionMedium(path, omega, speed, density)
  let a = 1,
    b = 0,
    c = 0,
    d = 1
  for (const s of path.sections) {
    const {
      a: sa,
      b: sb,
      c: sc,
      d: sd,
    } = sectionMatrix(s, omega, k, sectionDensity)
    ;[a, b, c, d] = [
      a * sa - b * sc,
      a * sb + b * sd,
      c * sa + d * sc,
      d * sd - c * sb,
    ]
  }
  const outletX =
    (omega * density * path.outletCorrectionMeters) /
    path.sections.at(-1)!.outletAreaSquareMeters
  const denominator = d - c * outletX
  const numerator =
    a * outletX +
    b +
    ((omega *
      density *
      (path.junctionInertanceLengthsMeters === undefined
        ? path.inletCorrectionMeters
        : path.inletCorrectionMeters +
          junctionLength(path.junctionInertanceLengthsMeters))) /
      path.sections[0]!.inletAreaSquareMeters) *
      denominator
  finiteResult(numerator, denominator)
  return { numerator, denominator }
}

/** Resistance is the total parallel-branch series resistance in Pa*s/m³.
 * End corrections are lumped inertances. The mouth is pressure-release;
 * no radiation resistance, directivity, bend loss or transverse modes are fitted.
 * mouthFlowRatio is total mouth flow / total throat flow.
 */
export function ductPathImpedance(
  path: DuctPath,
  frequency: number,
  soundSpeed: number,
  density: number,
  resistance = 0,
) {
  validateDuctPath(path)
  validateAcoustic(frequency, soundSpeed, density)
  if (!Number.isFinite(resistance) || resistance < 0)
    throw new RangeError('Invalid duct acoustic parameters')
  const { numerator, denominator } = terms(path, frequency, soundSpeed, density)
  // Bound exact pole evaluation to keep downstream complex arithmetic finite.
  const safeDenominator =
    Math.abs(denominator) < 1e-14
      ? (denominator < 0 ? -1 : 1) * 1e-14
      : denominator
  finiteResult(numerator / safeDenominator / path.count, 1 / safeDenominator)
  return {
    impedance: { re: resistance, im: numerator / safeDenominator / path.count },
    mouthFlowRatio: { re: 1 / safeDenominator, im: 0 },
  }
}

/** Cavity/duct reactive cancellation residual at one frequency, the
 * quantity ductPathTuning brackets: negative below the lowest tuning and
 * non-negative from it up to the first duct pole. It is linear in volume, so
 * two evaluations give the volume that tunes a path to a frequency. */
export function ductPathTuningResidual(
  path: DuctPath,
  volumeM3: number,
  frequency: number,
  soundSpeed: number,
): number {
  validateDuctPath(path)
  if (
    !inRange(volumeM3, 0, 1e9) ||
    !inRange(soundSpeed, 1, 1e6) ||
    !inRange(frequency, 1e-6, 1e6)
  )
    throw new RangeError('Invalid cavity parameters')
  const t = terms(path, frequency, soundSpeed, 1)
  return (
    ((2 * Math.PI * frequency * volumeM3) / soundSpeed ** 2) * t.numerator -
    path.count * t.denominator
  )
}

/** Lowest cavity/duct reactive admittance cancellation, excluding duct poles. */
export function ductPathTuning(
  path: DuctPath,
  volumeM3: number,
  soundSpeed: number,
): number {
  validateDuctTuning(path, volumeM3, soundSpeed)
  const length = rawEquivalentLength(path)
  const estimate =
    (soundSpeed / (2 * Math.PI)) *
    Math.sqrt(
      (path.count * path.sections[0]!.inletAreaSquareMeters) /
        (volumeM3 * length),
    )
  const physicalLength = path.sections.reduce(
    (sum, s) => sum + s.lengthMeters,
    0,
  )
  // Multiply admittance cancellation by the impedance numerator. This removes
  // tangent poles from the search, without mistaking a pole for a tuning root.
  const residual = (f: number) => {
    const t = terms(path, f, soundSpeed, 1)
    return (
      ((2 * Math.PI * f * volumeM3) / soundSpeed ** 2) * t.numerator -
      path.count * t.denominator
    )
  }
  const { k: wavenumberPerAngularFrequency } = sectionMedium(path, 1, soundSpeed, 1)
  const phaseFrequency = 1 / (physicalLength * wavenumberPerAngularFrequency)
  const step = Math.min(estimate / 32, phaseFrequency / 128)
  const maxHz = 1e6
  // At zero frequency the limiting residual is -count. Its matrix formula
  // divides by frequency, so start the bracket there without evaluating it.
  let low = 0
  for (let i = 0; i < 4096; i++) {
    let high = Math.min(low + step, maxHz)
    if (residual(high) >= 0) {
      for (let n = 0; n < 70; n++) {
        const mid = (low + high) / 2
        if (residual(mid) >= 0) high = mid
        else low = mid
      }
      return (low + high) / 2
    }
    if (high === maxHz) break
    low = high
  }
  throw new RangeError(
    'Could not bracket duct tuning within 4096 bounded steps and the supported 1 MHz search range',
  )
}

/** Maximum particle-speed magnitude per TOTAL inlet volume flow. Searches
 * each rigid-wall section, including interior standing-wave antinodes. */
export function ductPathPeakVelocityRatio(
  path: DuctPath,
  frequency: number,
  soundSpeed: number,
  density: number,
): number {
  const transfer = ductPathImpedance(path, frequency, soundSpeed, density)
  return peakVelocityForTransfer(path, frequency, soundSpeed, density, transfer)
}

/** Reuse the validated transfer when a circuit needs both impedance and airspeed. */
export function peakVelocityForTransfer(
  path: DuctPath,
  frequency: number,
  soundSpeed: number,
  density: number,
  transfer: ReturnType<typeof ductPathImpedance>,
): number {
  const omega = 2 * Math.PI * frequency
  const { k, sectionDensity } = sectionMedium(path, omega, soundSpeed, density)
  // Set per-duct mouth flow to one. Pressure is purely imaginary because the
  // mouth termination is inertive; inlet series loss does not change this ratio.
  let pressure =
    (omega * density * path.outletCorrectionMeters) /
    path.sections.at(-1)!.outletAreaSquareMeters
  let flow = 1
  let peak = 0
  let totalSamples = 0
  for (let i = path.sections.length - 1; i >= 0; i--) {
    const section = path.sections[i]!
    const { lengthMeters: length, inletAreaSquareMeters: inlet, outletAreaSquareMeters: outlet } = section
    // Retain the same acoustic-length and taper limits for all profiles.
    const samples = Math.max(
      16,
      Math.ceil(k * length * 8),
      Math.ceil(Math.abs(Math.log(outlet / inlet)) * 16),
    )
    totalSamples += samples + 1
    if (samples > 4096 || totalSamples > 16384)
      throw new RangeError(
        'Duct velocity requires too many samples: shorten path or reduce frequency',
      )
    const m = sectionMatrix(section, omega, k, sectionDensity)
    const inletPressure = m.a * pressure + m.b * flow
    const inletFlow = m.d * flow - m.c * pressure
    peak = Math.max(peak, Math.abs(inletFlow) / inlet, Math.abs(flow) / outlet)
    if (inlet === outlet) {
      // At distance x back from the mouth, U = flow cos(kx) + b sin(kx).
      // |U| reaches its amplitude at atan2(b, flow) modulo pi.
      const b = -pressure * (inlet * k / (omega * sectionDensity))
      const phase = Math.atan2(b, flow)
      const first = phase < 0 ? phase + Math.PI : phase
      if (first <= k * length) peak = Math.max(peak, Math.hypot(flow, b) / inlet)
    } else {
      // u = U/S and p = jP give u' = k²P/(omega rho) - (S'/S)u.
      // Bracket maxima by the sign of (u²)' so even the first and last
      // cells can contain a peak higher than both sampled endpoints.
      const logRatio = Math.log(outlet / inlet)
      const start = Math.sqrt(inlet)
      const change = Math.sqrt(outlet) - start
      const pressureFactor = k * k / (omega * sectionDensity)
      const slope = (area: number, p: number, uFlow: number) => {
        const velocity = uFlow / area
        const logSlope = section.profile === 'exponential'
          ? logRatio / length : (2 * change) / (length * Math.sqrt(area))
        // Only the sign of u·u' matters. A common positive scale keeps both
        // derivative terms finite even after large transfer-matrix gains.
        const scale = Math.max(Math.abs(p), Math.abs(velocity), Number.MIN_VALUE)
        finiteResult(scale)
        return Math.sign(velocity) * (pressureFactor * (p / scale) - logSlope * (velocity / scale))
      }
      const probe = (fraction: number) => {
        const area = section.profile === 'exponential'
          ? inlet * Math.exp(logRatio * fraction) : (start + change * fraction) ** 2
        const t = sectionMatrix(
          { ...section, lengthMeters: length * (1 - fraction), inletAreaSquareMeters: area },
          omega, k, sectionDensity,
        )
        const localFlow = t.d * flow - t.c * pressure
        peak = Math.max(peak, Math.abs(localFlow) / area)
        return slope(area, t.a * pressure + t.b * flow, localFlow)
      }
      let previous = slope(inlet, inletPressure, inletFlow)
      for (let j = 1; j <= samples; j++) {
        const next = j === samples ? slope(outlet, pressure, flow) : probe(j / samples)
        if (previous > 0 && next < 0) {
          let lo = (j - 1) / samples, hi = j / samples
          for (let n = 0; n < 24; n++) {
            const mid = (lo + hi) / 2
            if (probe(mid) > 0) lo = mid
            else hi = mid
          }
        }
        previous = next
      }
    }
    pressure = inletPressure
    flow = inletFlow
  }
  const result = (peak * Math.abs(transfer.mouthFlowRatio.re)) / path.count
  finiteResult(result)
  return result
}


/** Enclose the first positive physical tuning, or identify what prevented certification. */
export function boundDuctPathTuning(path: DuctPath, volumeM3: number, soundSpeed: number,
  options: DuctBoundOptions = {}): DuctBound<DuctTuningCertificate> {
  let estimate: number
  try {
    estimate = ductPathTuning(path, volumeM3, soundSpeed)
  } catch (error) {
    if (error instanceof RangeError && error.message.startsWith('Could not bracket'))
      return { status: 'unresolved', reason: 'bracket', splits: 0 }
    throw error
  }
  return tuningBounds(path, volumeM3, soundSpeed, estimate, options)
}

/** Bound the peak velocity over every position, per unit total throat flow. */
export function boundDuctPathPeakVelocityRatio(path: DuctPath, frequency: number,
  soundSpeed: number, density: number, options: DuctBoundOptions = {}): DuctBound<DuctPeakVelocityCertificate> {
  validateDuctPath(path)
  validateAcoustic(frequency, soundSpeed, density)
  return peakVelocityBounds(path, frequency, soundSpeed, density, options)
}
