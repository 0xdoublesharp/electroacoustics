import { binary64Dyad, roundRatio } from './binary64.js'

/** RMS phasors, exp(j omega t). */
export interface Complex {
  re: number
  im: number
}
export const c = (re: number, im = 0): Complex => ({ re, im })
export const add = (a: Complex, b: Complex): Complex =>
  c(a.re + b.re, a.im + b.im)
export const sub = (a: Complex, b: Complex): Complex =>
  c(a.re - b.re, a.im - b.im)
export const mul = (a: Complex, b: Complex): Complex =>
  c(a.re * b.re - a.im * b.im, a.im * b.re + a.re * b.im)
// Within this range every product, its rounding error, and the quotient stay
// normal, so the error-free transformations below are exact.
const smallest = 2 ** -100
const largest = 2 ** 100
const inQuickRange = (x: number) => {
  // Math.abs would convert a null or string component, which exactDiv rejects.
  if (!Number.isFinite(x)) return false
  const size = Math.abs(x)
  return size === 0 || (size >= smallest && size <= largest)
}

/** Rounding error of the binary64 product a * b (Dekker's exact product). */
function productError(a: number, b: number, product: number): number {
  const splitA = 134217729 * a
  const highA = splitA - (splitA - a)
  const lowA = a - highA
  const splitB = 134217729 * b
  const highB = splitB - (splitB - b)
  const lowB = b - highB
  return lowA * lowB - (((product - highA * highB) - lowA * highB) - highA * lowB)
}

/** Round (a b + c d) / (high + low) to nearest, or return NaN if the double-double
 * error bound cannot separate the quotient from a rounding boundary.
 */
function quickRatio(a: number, b: number, c: number, d: number, high: number, low: number): number {
  const p = a * b
  const q = c * d
  const sum = p + q
  const shifted = sum - p
  const sumError = (p - (sum - shifted)) + (q - shifted)
  const pError = productError(a, b, p)
  const qError = productError(c, d, q)
  // Two equal and opposite exact products give an exact zero.
  if (sum === 0) return pError === -qError ? 0 : NaN
  const tail = sumError + (pError + qError)
  const estimate = sum / high
  const product = estimate * high
  // The remainder of a correctly rounded quotient is exactly representable.
  const remainder = (sum - product) - productError(estimate, high, product)
  const correction = (remainder + (tail - estimate * low)) / high
  const error = 2 ** -98 * Math.abs(estimate) +
    2 ** -49 * (Math.abs(sumError) + Math.abs(pError) + Math.abs(qError)) / high
  const lower = estimate + (correction - error)
  return lower === estimate + (correction + error) ? lower : NaN
}

/** Correctly rounded quotient of finite binary64 phasors. */
export function div(a: Complex, b: Complex): Complex {
  if (inQuickRange(a.re) && inQuickRange(a.im) && inQuickRange(b.re) && inQuickRange(b.im)) {
    const p = b.re * b.re
    const q = b.im * b.im
    const high = p + q
    const larger = Math.max(p, q)
    const low = (Math.min(p, q) - (high - larger)) +
      (productError(b.re, b.re, p) + productError(b.im, b.im, q))
    if (high > 0) {
      const re = quickRatio(a.re, b.re, a.im, b.im, high, low)
      const im = quickRatio(a.im, b.re, -a.re, b.im, high, low)
      if (!Number.isNaN(re) && !Number.isNaN(im)) return c(re, im)
    }
  }
  return exactDiv(a, b)
}

/** Evaluate the quotient in exact integers when a component is near a rounding boundary. */
function exactDiv(a: Complex, b: Complex): Complex {
  if (![a.re, a.im, b.re, b.im].every(Number.isFinite))
    throw new RangeError('Complex division exceeds the supported numeric range')
  // The common power of two cancels in the quotient. Align to the smallest
  // nonzero component's exponent so ordinary phasors need no subnormal padding.
  const parts = [a.re, a.im, b.re, b.im].map(binary64Dyad)
  let base = 1024
  for (const { significand, exponent } of parts)
    if (significand !== 0n) base = Math.min(base, exponent)
  const integer = (index: number) => {
    const { significand, exponent } = parts[index]!
    return significand === 0n ? 0n : significand << BigInt(exponent - base)
  }
  const ar = integer(0), ai = integer(1), br = integer(2), bi = integer(3)
  const denominator = br * br + bi * bi
  if (denominator === 0n) throw new RangeError('Complex division exceeds the supported numeric range')
  const re = roundRatio(ar * br + ai * bi, denominator)
  const im = roundRatio(ai * br - ar * bi, denominator)
  if (!Number.isFinite(re) || !Number.isFinite(im))
    throw new RangeError('Complex division exceeds the supported numeric range')
  return c(re, im)
}
export const reciprocal = (a: Complex): Complex => div(c(1), a)
export const isFinitePhasor = (a: Complex): boolean => Number.isFinite(a.re) && Number.isFinite(a.im)
export const magnitude = (a: Complex): number => Math.hypot(a.re, a.im)
