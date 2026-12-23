import { passiveRadiatorTuningHz, radiatorParameters, type PassiveRadiator } from './passiveRadiator.js'
import type { CircuitInput } from './circuit.js'
import type { SealedAlignmentDriver } from './alignment.js'
import { refineCrossing, refineMaximum } from './refine.js'
import { snapshotRadiator } from './snapshot.js'

export interface AlignmentLosses {
  /** Positive cavity and vent Q, as in CircuitInput. Each defaults to Infinity. */
  leakageQuality?: number
  absorptionQuality?: number
  portQuality?: number
}

/** Polynomial coefficients in s, lowest order first. */
type Polynomial = readonly number[]
type Response = { numerator: Polynomial; denominator: Polynomial }

const plus = (a: Polynomial, b: Polynomial): number[] =>
  Array.from({ length: Math.max(a.length, b.length) }, (_, i) => (a[i] ?? 0) + (b[i] ?? 0))
const scaled = (a: Polynomial, factor: number): number[] => a.map((value) => value * factor)
const times = (a: Polynomial, b: Polynomial): number[] =>
  a.map((value, i) => [...Array<number>(i).fill(0), ...scaled(b, value)]).reduce(plus)

/** Coefficient of ω^(2m) in |p(jω)|², with a scale for relative residual checks. */
function squaredTerm(p: Polynomial, m: number): [number, number] {
  let sum = p[m]! ** 2
  let scale = sum
  for (let j = 1; m - j >= 0 && m + j < p.length; j++) {
    const product = 2 * p[m - j]! * p[m + j]!
    sum += j % 2 === 0 ? product : -product
    scale += Math.abs(product)
  }
  return [sum, scale]
}

/** |p(jω)|, with the highest power divided out so high frequencies stay in range. */
function relativeMagnitude(p: Polynomial, omega: number): number {
  let re = 0
  let im = 0
  // Horner's rule in 1/(jω) = −j/ω.
  for (const value of p) [re, im] = [value + im / omega, -re / omega]
  return Math.hypot(re, im)
}

const magnitudeAt = ({ numerator, denominator }: Response, omega: number) =>
  relativeMagnitude(numerator, omega) / relativeMagnitude(denominator, omega)

function requirePositive(message: string, ...values: number[]): void {
  if (values.some((value) => !Number.isFinite(value) || value <= 0)) throw new RangeError(message)
}

const continuationSteps = 32
const noAlignment = 'No maximally flat alignment was found for this driver and these losses'

/** Solve for the compliance ratio α and squared tuning variable that cancel the
 * two leading terms of |D|² − |N|² below the passband. The lossless vent has a
 * closed form. Losses and radiator stiffness then enter in small steps.
 */
function solveFlat(qts: number, response: (alpha: number, tuning: number, amount: number) => Response,
  steps = continuationSteps): [number, number] {
  // Without losses the two conditions are S = 1 + h² + α and S² + 2h² = 4Sh²
  // for S = 1/(2 Qts²) and h = fb/fs.
  const sum = 1 / (2 * qts ** 2)
  const tuning = sum ** 2 / (4 * sum - 2)
  const alpha = sum - 1 - tuning
  if (!(tuning > 0) || !(alpha > 0)) throw new RangeError(noAlignment)
  if (steps === 0) return [alpha, tuning]
  let point: [number, number] = [Math.log(alpha), Math.log(tuning)]
  for (let step = 1; step <= steps; step++) {
    const evaluate = ([a, t]: readonly [number, number]) => {
      const { numerator, denominator } = response(Math.exp(a), Math.exp(t), step / steps)
      const top = denominator.length - 1
      const gap = (m: number): [number, number] => {
        const [den, denScale] = squaredTerm(denominator, m)
        const [num, numScale] = squaredTerm(numerator, m)
        return [den - num, denScale + numScale]
      }
      return [gap(top - 1), gap(top - 2)] as const
    }
    const residual = (at: readonly [number, number]): [number, number] => {
      const [[f], [g]] = evaluate(at)
      return [f, g]
    }
    let change = Infinity
    for (let n = 0; n < 30 && change > 1e-13; n++) {
      const [f, g] = residual(point)
      const h = 1e-5
      const [fa, ga] = [1, -1].map((sign) => residual([point[0] + sign * h, point[1]]))
        .reduce((up, down) => [(up[0] - down[0]) / (2 * h), (up[1] - down[1]) / (2 * h)])
      const [ft, gt] = [1, -1].map((sign) => residual([point[0], point[1] + sign * h]))
        .reduce((up, down) => [(up[0] - down[0]) / (2 * h), (up[1] - down[1]) / (2 * h)])
      const determinant = fa * gt - ft * ga
      const da = (g * ft - f * gt) / determinant
      const dt = (f * ga - g * fa) / determinant
      point = [point[0] + da, point[1] + dt]
      const next = Math.max(Math.abs(da), Math.abs(dt))
      // Stop at roundoff, where the steps no longer shrink.
      if (next < 1e-9 && next >= change) break
      change = next
    }
    const [[f, fScale], [g, gScale]] = evaluate(point)
    if (!(change < 1e-9) || !(Math.abs(f) <= 1e-7 * fScale) || !(Math.abs(g) <= 1e-7 * gScale))
      throw new RangeError(noAlignment)
  }
  return [Math.exp(point[0]), Math.exp(point[1])]
}

/** Half-power frequency and passband peak, relative to the driver resonance. */
function measure(response: Response, tuning: number) {
  const at = (omega: number) => magnitudeAt(response, omega)
  const highest = 100 * Math.max(1, Math.sqrt(tuning))
  const grid = Array.from({ length: 1025 }, (_, i) => highest * 1e-4 ** (1 - i / 1024))
  const levels = grid.map(at)
  // Take the first upward crossing, so a radiator null above it counts as part
  // of the passband.
  const cut = levels.findIndex((level) => level >= Math.SQRT1_2)
  requirePositive(noAlignment, grid[cut - 1]!)
  const f3 = refineCrossing((omega) => at(omega) < Math.SQRT1_2, grid[cut - 1]!, grid[cut]!)
  const top = levels.indexOf(Math.max(...levels))
  const peak = refineMaximum(at, grid[top - 1]!, grid[top]!, grid[Math.min(top + 1, 1024)]!).value
  return { f3, peakDb: Math.max(0, 20 * Math.log10(peak)) }
}

function checkedDriver(driver: SealedAlignmentDriver, losses: AlignmentLosses) {
  const { fsHz, vasM3, qts, quantity = 1 } = driver
  const { leakageQuality = Infinity, absorptionQuality = Infinity, portQuality = Infinity } = losses
  requirePositive('Alignment requires positive, finite driver values', fsHz, vasM3, qts)
  if (!Number.isSafeInteger(quantity) || quantity < 1) throw new RangeError('Invalid driver quantity')
  const [leakage, absorption, port] = [leakageQuality, absorptionQuality, portQuality].map((quality) => {
    if (quality !== Infinity && !(Number.isFinite(quality) && quality > 0)) throw new RangeError('Loss Q must be positive, or Infinity for no loss')
    return 1 / quality
  }) as [number, number, number]
  return { fsHz, qts, totalVas: vasM3 * quantity, driverPolynomial: [1, 1 / qts, 1], leakage, absorption, port }
}

/** Size a vented box whose pressure response is maximally flat above cutoff.
 * The result uses the circuit's low-frequency model without coil inductance.
 */
export function ventedFlatAlignment(driver: SealedAlignmentDriver, losses: AlignmentLosses = {}) {
  const { fsHz, qts, totalVas, driverPolynomial, leakage, absorption, port } = checkedDriver(driver, losses)
  // Frequencies are relative to fs. The cavity admittance over sC is
  // s + g + h²/(s + r), and only absorption leaves the radiated flow.
  const response = (alpha: number, tuning: number, amount: number): Response => {
    const h = Math.sqrt(tuning)
    const branch = [h * port * amount, 1]
    const cavity = plus(times([h * (leakage + absorption) * amount, 1], branch), [tuning])
    return {
      numerator: times([0, 0, 1], times([h * absorption * amount, 1], branch)),
      denominator: plus(times(driverPolynomial, cavity), times([0, alpha], branch)),
    }
  }
  const lossless = leakage === 0 && absorption === 0 && port === 0
  const [alpha, tuning] = solveFlat(qts, response, lossless ? 0 : continuationSteps)
  const { f3, peakDb } = measure(response(alpha, tuning, 1), tuning)
  const result = { volumeM3: totalVas / alpha, tuningHz: fsHz * Math.sqrt(tuning), alpha, f3Hz: fsHz * f3, peakDb }
  requirePositive('Alignment exceeds numeric support', result.volumeM3, result.tuningHz, result.f3Hz)
  return result
}

/** Size the box and the moving mass of fixed radiators for a response that is
 * maximally flat above cutoff. The mass in the supplied radiator is not used
 * beyond reporting the change.
 */
export function passiveRadiatorFlatAlignment(driver: SealedAlignmentDriver, source: PassiveRadiator,
  medium: CircuitInput['medium'], losses: Omit<AlignmentLosses, 'portQuality'> = {}) {
  const { fsHz, qts, totalVas, driverPolynomial, leakage, absorption } = checkedDriver(driver, losses)
  const radiator = snapshotRadiator(source)
  const { stiffness, areaTerm } = radiatorParameters(radiator)
  const { densityKgM3, soundSpeedMps } = medium
  requirePositive('Invalid medium', densityKgM3, soundSpeedMps)
  const capturedMedium = { densityKgM3, soundSpeedMps }
  const omegaS = 2 * Math.PI * fsHz
  // The tuning variable is the squared radiator frequency on cavity stiffness alone.
  const massFor = (alpha: number, tuning: number) =>
    areaTerm * densityKgM3 * soundSpeedMps ** 2 * alpha / (totalVas * tuning * omegaS ** 2)
  const response = (alpha: number, tuning: number, amount: number): Response => {
    const mass = massFor(alpha, tuning)
    const h = Math.sqrt(tuning)
    const branch = [amount * stiffness / (mass * omegaS ** 2),
      amount * radiator.mechanicalResistanceNsPerM / (mass * omegaS), 1]
    const cavity = plus(times([h * (leakage + absorption) * amount, 1], branch), [0, tuning])
    return {
      numerator: times([0, 0, 1], times([h * absorption * amount, 1], branch)),
      denominator: plus(times(driverPolynomial, cavity), times([0, alpha], branch)),
    }
  }
  const [alpha, tuning] = solveFlat(qts, response)
  const { f3, peakDb } = measure(response(alpha, tuning, 1), tuning)
  const movingMassKg = massFor(alpha, tuning)
  // The free radiator resonance is a response null, so it must lie below cutoff.
  if (!(Math.sqrt(stiffness / movingMassKg) < f3 * omegaS))
    throw new RangeError('The flat alignment puts the free radiator resonance at or above cutoff')
  const volumeM3 = totalVas / alpha
  requirePositive('Alignment exceeds numeric support', volumeM3, movingMassKg)
  return { volumeM3, movingMassKg, addedMassKg: movingMassKg - radiator.movingMassKg,
    tuningHz: passiveRadiatorTuningHz({ ...radiator, movingMassKg }, volumeM3, capturedMedium), alpha, f3Hz: fsHz * f3, peakDb }
}
