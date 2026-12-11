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
/** Correctly rounded quotient of finite binary64 phasors. */
export function div(a: Complex, b: Complex): Complex {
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
export const magnitude = (a: Complex): number => Math.hypot(a.re, a.im)
