import { add, c, reciprocal, type Complex } from './complex.js'
import type { ThieleSmallDriver } from './circuit.js'

/** Optional parallel elements in series with leHenries. */
export const coilBranchKeys = ['l2Henries', 'r2Ohms', 'k2SemiHenries'] as const
export type CoilBranchKey = typeof coilBranchKeys[number]

const binary64 = {
  zero: 0, one: 1, two: 2,
  plus: (a: number, b: number) => a + b,
  times: (a: number, b: number) => a * b,
  quotient: (a: number, b: number) => a / b,
  root: Math.sqrt,
}

type Arithmetic<T> = { [K in keyof typeof binary64]:
  typeof binary64[K] extends number ? T : (...values: T[]) => T }

/** Conductance G and inductive susceptance B of the parallel branch, so that
 * its admittance is G − jB. The semi-inductance K√(jω) has admittance
 * (1 − j)/(K√(2ω)). Returns undefined if the driver has no such branch, which
 * keeps plain coils on their original arithmetic.
 */
export function coilBranch<T>(elements: { [K in CoilBranchKey]?: T | undefined }, math: Arithmetic<T>) {
  const { l2Henries, r2Ohms, k2SemiHenries } = elements
  if (l2Henries === undefined && r2Ohms === undefined && k2SemiHenries === undefined) return undefined
  const { zero, one, two, plus, times, quotient, root } = math
  const resistive = r2Ohms === undefined ? zero : quotient(one, r2Ohms)
  return (omega: T) => {
    const semi = k2SemiHenries === undefined ? zero
      : quotient(one, times(k2SemiHenries, root(times(two, omega))))
    const inductive = l2Henries === undefined ? zero : quotient(one, times(omega, l2Henries))
    return { conductance: plus(resistive, semi), susceptance: plus(inductive, semi) }
  }
}

export function validCoil(driver: ThieleSmallDriver): boolean {
  return Number.isFinite(driver.leHenries) && driver.leHenries >= 0 &&
    coilBranchKeys.every((key) => {
      const value = driver[key]
      return value === undefined || (Number.isFinite(value) && value > 0)
    })
}

/** Blocked impedance of one voice coil. */
export function voiceCoilImpedance(driver: ThieleSmallDriver): (omega: number) => Complex {
  const { reOhms, leHenries, l2Henries, k2SemiHenries } = driver
  const branch = coilBranch(driver, binary64)
  return (omega) => {
    const series = c(reOhms, omega * leHenries)
    if (!branch) return series
    // An overflow in a present reactance would drop that element from the branch.
    if ((l2Henries !== undefined && !Number.isFinite(omega * l2Henries)) ||
        (k2SemiHenries !== undefined && !Number.isFinite(k2SemiHenries * Math.sqrt(2 * omega))))
      throw new RangeError('Impedance exceeds numeric support')
    const { conductance, susceptance } = branch(omega)
    return add(series, reciprocal(c(conductance, -susceptance)))
  }
}
