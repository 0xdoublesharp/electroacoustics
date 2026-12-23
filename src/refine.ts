const golden = (Math.sqrt(5) - 1) / 2

/** Refine a sampled maximum inside [low, high] by golden-section search. The
 * result is a local maximum that is never below the sampled one.
 */
export function refineMaximum(value: (x: number) => number, low: number, sampled: number, high: number) {
  let best = { x: sampled, value: value(sampled) }
  const at = (x: number) => {
    const point = { x, value: value(x) }
    if (point.value > best.value) best = point
    return point
  }
  at(low)
  at(high)
  let left = at(high - golden * (high - low))
  let right = at(low + golden * (high - low))
  // A smooth maximum is flat to roundoff within a square root of epsilon. Stop
  // as well once rounding leaves no two distinct probes inside the interval.
  while (high - low > 1e-9 * high && low < left.x && left.x < right.x && right.x < high) {
    if (left.value >= right.value) {
      high = right.x
      right = left
      left = at(high - golden * (high - low))
    } else {
      low = left.x
      left = right
      right = at(low + golden * (high - low))
    }
  }
  return best
}

/** Bisect to adjacent binary64 numbers, given below(low) and not below(high). */
export function refineCrossing(below: (x: number) => boolean, low: number, high: number): number {
  for (;;) {
    const middle = low + (high - low) / 2
    // The negated form also ends the search for a NaN bound.
    if (!(middle > low && middle < high)) return high
    if (below(middle)) low = middle
    else high = middle
  }
}
