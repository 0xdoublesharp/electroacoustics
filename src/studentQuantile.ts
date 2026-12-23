import { refineCrossing } from './refine.js'

/** Two-sided probability P(|T| ≤ t) of Student's distribution with integer
 * degrees of freedom. Repeated integration by parts of the density under
 * t = √ν tan θ leaves a finite sum of powers of cos θ.
 */
export function studentProbability(t: number, degreesOfFreedom: number): number {
  const angle = Math.atan(t / Math.sqrt(degreesOfFreedom))
  const cosine = Math.cos(angle)
  const odd = degreesOfFreedom % 2 === 1
  let term = odd ? cosine : 1
  let sum = degreesOfFreedom === 1 ? 0 : term
  for (let power = odd ? 3 : 2; power <= degreesOfFreedom - 2; power += 2) {
    term *= cosine ** 2 * (power - 1) / power
    sum += term
  }
  return odd ? 2 / Math.PI * (angle + Math.sin(angle) * sum) : Math.sin(angle) * sum
}

/** Half-width of the central 95% range in standard errors. */
export function studentQuantile95(degreesOfFreedom: number): number {
  return refineCrossing((t) => studentProbability(t, degreesOfFreedom) < 0.95, 1, 13)
}
