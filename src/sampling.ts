export interface SamplingOptions {
  minHz: number
  maxHz: number
  initialPoints?: number
  maxPoints?: number
  relativeTolerance?: number
  landmarksHz?: readonly number[]
  /** Required boundaries that may reduce regular seeds to fit maxPoints.
   * The original grid and landmarks must still fit before reserving them.
   */
  reservedLandmarksHz?: readonly number[]
}

interface Evaluated<T> {
  frequency: number
  value: T
  metrics: readonly number[]
}

interface Interval<T> {
  left: Evaluated<T>
  right: Evaluated<T>
}

export function sampleAdaptive<T>(
  evaluate: (frequency: number) => T,
  metrics: (value: T) => readonly number[],
  source: SamplingOptions,
): {
  samples: { frequency: number; value: T }[]
  diagnostics: {
    converged: boolean
    evaluations: number
    maxPoints: number
    relativeTolerance: number
    unresolvedIntervals: number
    maxEstimatedError: number
  }
} {
  const options = {
    ...source,
    landmarksHz: [...(source.landmarksHz ?? [])],
  }
  const reservedLandmarks = [...(source.reservedLandmarksHz ?? [])]
  const landmarks = [...options.landmarksHz, ...reservedLandmarks]
  const initialPoints = options.initialPoints ?? 48
  const maxPoints = options.maxPoints ?? 768
  const relativeTolerance = options.relativeTolerance ?? 0.005
  validateOptions(
    options.minHz,
    options.maxHz,
    initialPoints,
    maxPoints,
    relativeTolerance,
    landmarks,
  )

  const frequencies = initialFrequencies(
    options.minHz,
    options.maxHz,
    initialPoints,
    options.landmarksHz,
  )
  if (frequencies.size > maxPoints)
    throw new RangeError('Initial grid and landmarks exceed maxPoints')

  if (reservedLandmarks.length > 0) {
    const required = new Set([options.minHz, options.maxHz])
    for (const hz of reservedLandmarks)
      if (hz >= options.minHz && hz <= options.maxHz) required.add(hz)

    // Replace near-coincident seeds and ordinary landmarks with the exact
    // boundary before thinning. Never merge two required frequencies.
    const boundaries = [...required].sort((a, b) => a - b)
    const ordinary = new Set(options.landmarksHz)
    const removable: number[] = []
    let right = 1
    for (const hz of [...frequencies].sort((a, b) => a - b)) {
      if (required.has(hz)) continue
      while (boundaries[right]! < hz) right++
      if (nearFrequency(boundaries[right - 1]!, hz) || nearFrequency(hz, boundaries[right]!))
        frequencies.delete(hz)
      else if (!ordinary.has(hz)) removable.push(hz)
    }
    for (const hz of required) frequencies.add(hz)
    const excess = frequencies.size - maxPoints
    if (excess > removable.length)
      throw new RangeError('Initial grid and landmarks exceed maxPoints')
    for (let i = 0; i < excess; i++)
      frequencies.delete(removable[Math.floor((i + 0.5) * removable.length / excess)]!)
  }

  let metricCount: number | undefined
  const evaluated: Evaluated<T>[] = []
  const evaluateAt = (frequency: number): Evaluated<T> => {
    const value = evaluate(frequency)
    const measured = [...metrics(value)]
    if (measured.length === 0)
      throw new RangeError('Sampling metrics must be nonempty')
    if (metricCount !== undefined && measured.length !== metricCount)
      throw new RangeError('Sampling metrics must have constant length')
    if (!measured.every(Number.isFinite))
      throw new RangeError('Sampling metrics must be finite')
    metricCount = measured.length
    const point = { frequency, value, metrics: measured }
    evaluated.push(point)
    return point
  }

  const initial = [...frequencies].sort((a, b) => a - b).map(evaluateAt)
  const pending: Interval<T>[] = []
  for (let index = 1; index < initial.length; index += 1)
    pending.push({ left: initial[index - 1]!, right: initial[index]! })

  let unresolvedIntervals = 0
  let maxAcceptedError = 0
  for (const interval of pending) {
    const midpoint = geometricMidpoint(
      interval.left.frequency,
      interval.right.frequency,
    )
    if (
      midpoint === interval.left.frequency ||
      midpoint === interval.right.frequency
    )
      // No representable interior frequency remains to probe.
      continue
    if (evaluated.length >= maxPoints) {
      unresolvedIntervals++
      continue
    }
    const middle = evaluateAt(midpoint)
    const error = interpolationError(interval.left, middle, interval.right)
    if (error > relativeTolerance) {
      pending.push({ left: interval.left, right: middle })
      pending.push({ left: middle, right: interval.right })
    } else maxAcceptedError = Math.max(maxAcceptedError, error)
  }

  return {
    samples: evaluated
      .sort((a, b) => a.frequency - b.frequency)
      .map(({ frequency, value }) => ({ frequency, value })),
    diagnostics: {
      converged: unresolvedIntervals === 0,
      evaluations: evaluated.length,
      maxPoints,
      relativeTolerance,
      unresolvedIntervals,
      maxEstimatedError:
        unresolvedIntervals === 0 ? maxAcceptedError : Infinity,
    },
  }
}

function validateOptions(
  minHz: number,
  maxHz: number,
  initialPoints: number,
  maxPoints: number,
  tolerance: number,
  landmarks: readonly number[],
): void {
  if (
    !Number.isFinite(minHz) ||
    minHz <= 0 ||
    !Number.isFinite(maxHz) ||
    maxHz <= minHz
  )
    throw new RangeError(
      'Frequency bounds must be finite, positive and increasing',
    )
  if (!Number.isSafeInteger(initialPoints) || initialPoints < 2)
    throw new RangeError('initialPoints must be an integer of at least 2')
  if (
    !Number.isSafeInteger(maxPoints) ||
    maxPoints < initialPoints ||
    maxPoints > 8_192
  )
    throw new RangeError(
      'maxPoints must be an integer from initialPoints to 8192',
    )
  if (!Number.isFinite(tolerance) || tolerance <= 0 || tolerance > 1)
    throw new RangeError('relativeTolerance must be finite and in (0, 1]')
  if (!landmarks.every(Number.isFinite))
    throw new RangeError('Landmark frequencies must be finite')
}

/** Both samplers require distinct, ordered seeds inside the requested band. */
export function logFrequencies(minHz: number, maxHz: number, count: number): number[] {
  const logMin = Math.log(minHz)
  const logSpan = Math.log(maxHz) - logMin
  const frequencies: number[] = [minHz]
  for (let index = 1; index < count - 1; index += 1) {
    const hz = Math.exp(logMin + (index / (count - 1)) * logSpan)
    if (hz <= frequencies[index - 1]! || hz >= maxHz)
      throw new RangeError('Frequency range exceeds supported numerical resolution')
    frequencies.push(hz)
  }
  frequencies.push(maxHz)
  return frequencies
}

/** Relative spacing below which phase roundoff can dominate a finite difference. */
export const sharedWidth = 1e-9

export function nearFrequency(a: number, b: number): boolean {
  return Math.abs(a - b) <= 4 * Number.EPSILON * Math.max(a, b)
}

function initialFrequencies(
  minHz: number,
  maxHz: number,
  count: number,
  landmarks: readonly number[],
): Set<number> {
  const frequencies = logFrequencies(minHz, maxHz, count)
  for (const landmark of landmarks) {
    if (landmark < minHz || landmark > maxHz) continue
    const nearIndex = frequencies.findIndex((frequency) => nearFrequency(frequency, landmark))
    if (nearIndex > 0 && nearIndex < count - 1)
      frequencies[nearIndex] = landmark
    else if (nearIndex < 0) frequencies.push(landmark)
  }
  return new Set(frequencies)
}

function geometricMidpoint(left: number, right: number): number {
  const midpoint = Math.exp(
    Math.log(left) + (Math.log(right) - Math.log(left)) / 2,
  )
  // Log/exp can lose the few low bits that distinguish close frequencies.
  return midpoint > left && midpoint < right
    ? midpoint
    : left + (right - left) / 2
}

function interpolationError<T>(
  left: Evaluated<T>,
  middle: Evaluated<T>,
  right: Evaluated<T>,
): number {
  let maximum = 0
  for (let index = 0; index < middle.metrics.length; index += 1) {
    const actual = middle.metrics[index]!
    const scale = Math.max(
      Math.abs(left.metrics[index]!),
      Math.abs(actual),
      Math.abs(right.metrics[index]!),
      1e-12,
    )
    const expectedNormalized =
      left.metrics[index]! / scale / 2 + right.metrics[index]! / scale / 2
    maximum = Math.max(maximum, Math.abs(actual / scale - expectedNormalized))
  }
  return maximum
}
