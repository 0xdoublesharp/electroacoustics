import type { BiquadCoefficients } from './filters.js'
import type { IntervalMath } from './interval.js'

export function validateBiquad({ b0, b1, b2, a1, a2 }: Readonly<BiquadCoefficients>): void {
  // Test |a1| < 1 + a2 by subtracting nearby values at the stability
  // boundary. Rounding 1 + a2 first can reject a stable imported filter.
  const absA1 = Math.abs(a1)
  if (![b0, b1, b2, a1, a2].every(Number.isFinite) || Math.abs(a2) >= 1 ||
      (absA1 < 0.5 ? 1 + a2 <= absA1 : absA1 - 1 >= a2))
    throw new RangeError('Biquad coefficients must be finite with poles strictly inside the unit circle')
}

export function isUnity({ b0, b1, b2, a1, a2 }: Readonly<BiquadCoefficients>): boolean {
  return b0 === 1 && b1 === a1 && b2 === a2
}

/** Numerator and denominator after multiplying both by z on the unit circle. */
export function centeredBiquad<T>(
  { b0, b1, b2, a1, a2 }: Readonly<BiquadCoefficients>, versine: T, sine: T,
  { exact, minus, one, plus, times }: IntervalMath<T>,
) {
  const bSum = plus(exact(b0), exact(b2))
  const aSum = plus(one, exact(a2))
  return {
    numReal: minus(plus(exact(b1), bSum), times(bSum, versine)),
    denReal: minus(plus(exact(a1), aSum), times(aSum, versine)),
    numImag: times(minus(exact(b0), exact(b2)), sine),
    denImag: times(minus(one, exact(a2)), sine),
  }
}
