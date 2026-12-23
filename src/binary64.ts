const bits = new DataView(new ArrayBuffer(8))

/** Decompose a finite binary64 value without performing floating-point arithmetic. */
export function binary64Dyad(value: number): { significand: bigint; exponent: number } {
  bits.setFloat64(0, value)
  const high = bits.getUint32(0)
  const biasedExponent = (high >>> 20) & 2047
  // The 53-bit mantissa is an exact Number, so only one BigInt is allocated.
  const mantissa = ((high & 0xfffff) + (biasedExponent === 0 ? 0 : 0x100000)) * 2 ** 32 + bits.getUint32(4)
  return {
    significand: BigInt(high >>> 31 === 0 ? mantissa : -mantissa),
    exponent: Math.max(biasedExponent, 1) - 1075,
  }
}

/** Number of bits in a positive integer. */
export function bitLength(value: bigint): number {
  const digits = value.toString(16)
  return 4 * digits.length - Math.clz32(parseInt(digits[0]!, 16)) + 28
}

/** Round an exact ratio with a positive divisor to binary64, ties to even. */
export function roundRatio(numerator: bigint, denominator: bigint): number {
  if (numerator === 0n) return 0
  const magnitude = numerator < 0n ? -numerator : numerator
  let exponent = bitLength(magnitude) - bitLength(denominator)
  if (exponent >= 0 ? magnitude < denominator << BigInt(exponent)
    : magnitude << BigInt(-exponent) < denominator) exponent -= 1

  const unitExponent = Math.max(exponent - 52, -1074)
  const dividend = magnitude << BigInt(Math.max(0, -unitExponent))
  const divisor = denominator << BigInt(Math.max(0, unitExponent))
  const whole = dividend / divisor
  const twiceRemainder = 2n * (dividend - whole * divisor)
  const roundsUp = twiceRemainder > divisor || (twiceRemainder === divisor && whole % 2n === 1n)
  const rounded = whole + BigInt(roundsUp)
  return (numerator < 0n ? -1 : 1) * Number(rounded) * 2 ** unitExponent
}
