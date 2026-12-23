import { binary64Dyad, bitLength, roundRatio } from './binary64.js'
import { binary64Intervals, IntervalRangeError, type IntervalMath } from './interval.js'

/** An enclosure whose endpoints are exact integers divided by 2^160. */
export interface DyadicInterval {
  lo: bigint
  hi: bigint
}

const precision = 160
const shiftBits = BigInt(precision)
const scale = 1n << shiftBits
const scaleSquared = scale * scale
const zero = { lo: 0n, hi: 0n }
const one = { lo: scale, hi: scale }

const min = (a: bigint, b: bigint) => a <= b ? a : b
const max = (a: bigint, b: bigint) => a >= b ? a : b

function floor(numerator: bigint, denominator: bigint): bigint {
  const truncated = numerator / denominator
  // Truncation exceeds the floor only for an inexact negative quotient.
  return (numerator < 0n) !== (denominator < 0n) && truncated * denominator !== numerator
    ? truncated - 1n : truncated
}

const ceil = (numerator: bigint, denominator: bigint) => -floor(-numerator, denominator)

function exact(value: number): DyadicInterval {
  if (!Number.isFinite(value)) throw new IntervalRangeError()
  const { significand, exponent } = binary64Dyad(value)
  const shift = BigInt(-exponent - precision)
  const lower = significand >> shift
  // BigInt right shift rounds toward minus infinity, even for negative inputs.
  return { lo: lower, hi: -(-significand >> shift) }
}

const plus = (a: DyadicInterval, b: DyadicInterval): DyadicInterval =>
  ({ lo: a.lo + b.lo, hi: a.hi + b.hi })
const minus = (a: DyadicInterval, b: DyadicInterval): DyadicInterval =>
  ({ lo: a.lo - b.hi, hi: a.hi - b.lo })

function times(a: DyadicInterval, b: DyadicInterval): DyadicInterval {
  if ((a.lo === 0n && a.hi === 0n) || (b.lo === 0n && b.hi === 0n)) return zero
  // Known signs select the extreme products without forming all four.
  if (b.lo >= 0n) {
    if (a.lo >= 0n) return { lo: (a.lo * b.lo) >> shiftBits, hi: -(-(a.hi * b.hi) >> shiftBits) }
    if (a.hi <= 0n) return { lo: (a.lo * b.hi) >> shiftBits, hi: -(-(a.hi * b.lo) >> shiftBits) }
  }
  const p = a.lo * b.lo
  const q = a.lo * b.hi
  const r = a.hi * b.lo
  const s = a.hi * b.hi
  // Arithmetic shift is exact floor division by 2^precision, even below zero.
  return { lo: min(min(p, q), min(r, s)) >> shiftBits,
    hi: -(-max(max(p, q), max(r, s)) >> shiftBits) }
}

function reciprocal(b: DyadicInterval): DyadicInterval {
  if (b.lo <= 0n && b.hi >= 0n) throw new IntervalRangeError()
  return { lo: floor(scaleSquared, b.hi), hi: ceil(scaleSquared, b.lo) }
}

const quotient = (a: DyadicInterval, b: DyadicInterval): DyadicInterval => times(a, reciprocal(b))

/** Reuse the reciprocal of a constant divisor. The bounds equal those of quotient. */
export function divideBy(divisor: number): (a: DyadicInterval) => DyadicInterval {
  const factor = reciprocal(exact(divisor))
  return (a) => times(a, factor)
}

function square(a: DyadicInterval): DyadicInterval {
  const near = max(0n, max(a.lo, -a.hi))
  const far = max(-a.lo, a.hi)
  return { lo: (near * near) >> shiftBits, hi: -(-(far * far) >> shiftBits) }
}

function integerSqrt(value: bigint): bigint {
  if (value === 0n) return value
  // Start Newton's descent just above the root of the leading 100 bits. Any
  // start at or above the floor of the root converges to the same integer.
  const half = Math.max(0, Math.ceil((bitLength(value) - 100) / 2))
  const leading = Math.sqrt(Number(value >> BigInt(2 * half))) * (1 + 2 ** -50)
  let upper = (BigInt(Math.ceil(leading)) + 1n) << BigInt(half)
  for (;;) {
    const candidate = (upper + value / upper) >> 1n
    if (candidate >= upper) return upper
    upper = candidate
  }
}

function root(a: DyadicInterval): DyadicInterval {
  const lo = integerSqrt(max(0n, a.lo) * scale)
  const highSquare = a.hi * scale
  const hi = a.lo === a.hi ? lo : integerSqrt(highSquare)
  return { lo, hi: hi * hi === highSquare ? hi : hi + 1n }
}

// The exponential and trigonometric Taylor remainders below are less than
// 2^-55. The bound covers the exact real function before dyadic rounding.
const remainder = 1n << BigInt(precision - 55)
const taylorError = { lo: -remainder, hi: remainder }
const pi = { lo: exact(3.141592653589793).lo, hi: exact(3.141592653589794).hi }
// Tighter pi bracket (3.14159265358979323846, 3.14159265358979323847) from
// Mathlib's pi_gt_d20/pi_lt_d20, used only by point biquad evaluation so
// released certificate arithmetic stays unchanged.
const pi20Scale = 10n ** 20n
export const dyadicPi20: DyadicInterval = {
  lo: floor(314159265358979323846n * scale, pi20Scale),
  hi: ceil(314159265358979323847n * scale, pi20Scale),
}
const ln10 = { lo: exact(2.3025850925).lo, hi: exact(2.3025850935).hi }

const halve = divideBy(2)
const expDivisors = Array.from({ length: 18 }, (_, i) => divideBy(i + 1))
const cosineDivisors = Array.from({ length: 11 }, (_, i) => divideBy((2 * i + 2) * (2 * i + 1)))
const sineDivisors = Array.from({ length: 11 }, (_, i) => divideBy((2 * i + 3) * (2 * i + 2)))

function exp(a: DyadicInterval): DyadicInterval {
  let squarings = 0
  let argument = a
  if (max(-a.lo, a.hi) > 1024n * scale) throw new IntervalRangeError()
  while (max(-argument.lo, argument.hi) > scale) {
    argument = halve(argument)
    squarings += 1
  }
  let sum = one
  for (let n = 18; n > 0; n -= 1)
    sum = plus(one, expDivisors[n - 1]!(times(argument, sum)))
  sum = plus(sum, taylorError)
  for (let n = 0; n < squarings; n += 1) sum = square(sum)
  return sum
}

function firstQuadrant(angle: DyadicInterval): [DyadicInterval, DyadicInterval] {
  function at(x: bigint, degree: 0 | 1) {
    const argument = { lo: x, hi: x }
    const negativeSquare = minus(zero, square(argument))
    const divisors = degree === 0 ? cosineDivisors : sineDivisors
    let polynomial = one
    for (let n = 11; n > 0; n -= 1)
      polynomial = plus(one, divisors[n - 1]!(times(negativeSquare, polynomial)))
    // For 0 ≤ x ≤ 2, the first omitted terms x^24/24! and x^25/25!
    // are both ≤ x·2^-55. A fixed absolute error swamps narrow LF filters.
    return plus(times(polynomial, degree === 0 ? one : argument), times(argument, taylorError))
  }
  const left = max(0n, angle.lo)
  const right = min(ceil(pi.hi, 2n), angle.hi)
  return [
    { lo: max(0n, at(left, 1).lo), hi: 2n * right >= pi.lo ? scale : min(scale, at(right, 1).hi) },
    { lo: max(0n, at(right, 0).lo), hi: min(scale, at(left, 0).hi) },
  ]
}

export const dyadicIntervals: IntervalMath<DyadicInterval> = {
  exact, zero, one, pi, ln10, plus, minus, times, quotient, square, root, exp, firstQuadrant,
  maximum: (values) => values.reduce((a, b) => ({ lo: max(a.lo, b.lo), hi: max(a.hi, b.hi) })),
}

/** Convert exact endpoints to binary64 and widen by one representable step. */
export function outwardBinary64(bound: DyadicInterval) {
  const math = binary64Intervals
  return {
    lo: math.plus(math.exact(roundRatio(bound.lo, scale)), math.zero).lo,
    hi: math.plus(math.exact(roundRatio(bound.hi, scale)), math.zero).hi,
  }
}

/** Return a binary64 value whose error is no more than
 * 2^-40 × max(1, |x|) for every exact x in the enclosure.
 */
export function verifiedRepresentative(a: DyadicInterval): number {
  const candidate = roundRatio(a.lo + a.hi, 2n * scale)
  const rounded = exact(candidate)
  const error = max(rounded.hi - a.lo, a.hi - rounded.lo)
  const reference = max(scale, max(a.lo, -a.hi))
  if (error > reference >> 40n) throw new IntervalRangeError()
  return candidate
}
