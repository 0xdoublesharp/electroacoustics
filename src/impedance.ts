import { createCircuitImpedance, type CircuitInput, type ThieleSmallDriver } from './circuit.js'
import { add, c, div, magnitude, sub, type Complex } from './complex.js'
import { driverMotor } from './driverMotor.js'
import { certifyImpedanceFit, classifyImpedanceFit, driverFitSweeps, enclosureFitSweeps, evaluateImpedanceFit, impedanceFitRequest,
  matchesImpedanceFit, midpoint, replayImpedanceFit, type EnclosureFitRange, type FitRange, type ImpedanceFitCertificate } from './impedanceCert.js'
import { enclosedOr } from './interval.js'
import { snapshotCircuit, snapshotDriver, snapshotDriverFit, snapshotFitOptions,
  snapshotFitRanges, snapshotSamples } from './snapshot.js'
import { studentQuantile95 } from './studentQuantile.js'
import { coilBranchKeys, validCoil, voiceCoilImpedance, type CoilBranchKey } from './voiceCoil.js'

export type { ImpedanceFitCertificate } from './impedanceCert.js'

type Medium = CircuitInput['medium']
export type DriverMeasurementCondition =
  | { kind: 'free-air' }
  | { kind: 'added-mass'; massKg: number }
  | { kind: 'sealed-box'; volumeM3: number }

export interface ImpedanceSample {
  frequency: number
  /** Magnitude in ohms, or complex impedance in the exp(jωt) convention. */
  impedanceOhms: number | Complex
}

export interface ImpedanceFitOptions {
  maxIterations?: number
  /** Relative RMS target and projected-gradient tolerance. */
  tolerance?: number
  /** Normalized step size that ends the search. Defaults to tolerance. */
  normalizedStepTolerance?: number
  /** Maximum exact-model steps that finish a search ending short of a tolerance.
   * Default 12. Use 0 to keep the search endpoint.
   */
  maxRefinementSteps?: number
}

export type ImpedanceFitStatus = 'residual-target' | 'stationary' | 'bound-constrained' |
  'poorly-identified' | 'stalled' | 'iteration-limit'

const positive = (x: number) => Number.isFinite(x) && x > 0

/** Evaluate single-driver impedance in free air or with a known perturbation. */
export function createDriverImpedance(driver: ThieleSmallDriver, medium: Medium,
  condition: DriverMeasurementCondition = { kind: 'free-air' }): (frequency: number) => Complex {
  const snapshot = snapshotDriver(driver)
  const { cms, mms, rms, blSquared } = driverMotor(snapshot, medium)
  if (![snapshot.fsHz, snapshot.vasM3, snapshot.qes, snapshot.qms, snapshot.reOhms, snapshot.sdM2,
    medium.densityKgM3, medium.soundSpeedMps, cms, mms, rms, blSquared].every(positive) ||
    !validCoil(snapshot))
    throw new RangeError('Invalid driver impedance parameters')

  const coil = voiceCoilImpedance(snapshot)
  let mass = mms
  let stiffness = 1 / cms
  if (condition?.kind === 'added-mass') {
    if (!positive(condition.massKg)) throw new RangeError('Added mass must be positive and finite')
    mass += condition.massKg
  } else if (condition?.kind === 'sealed-box') {
    if (!positive(condition.volumeM3)) throw new RangeError('Test-box volume must be positive and finite')
    stiffness *= 1 + snapshot.vasM3 / condition.volumeM3
  } else if (condition?.kind !== 'free-air') throw new RangeError('Invalid driver measurement condition')
  return (frequency) => {
    if (!positive(frequency)) throw new RangeError('Impedance frequency must be positive and finite')
    const w = 2 * Math.PI * frequency
    if (!Number.isFinite(w)) throw new RangeError('Impedance exceeds numeric support')
    const result = add(coil(w),
      div(c(blSquared), c(rms, w * mass - stiffness / w)))
    if (![result.re, result.im].every(Number.isFinite)) throw new RangeError('Impedance exceeds numeric support')
    return result
  }
}

function checkSampleCount(samples: readonly ImpedanceSample[]) {
  if (!Array.isArray(samples) || !samples.length || samples.length > 4096)
    throw new RangeError('Supply 1 to 4096 impedance samples')
}

function distinctFrequencies(samples: readonly ImpedanceSample[]) {
  checkSampleCount(samples)
  return new Set(samples.map((sample) => sample?.frequency)).size
}

/** Evaluate the model directly at the measured frequencies. */
export function impedanceResiduals(samples: readonly ImpedanceSample[], impedanceAt: (frequency: number) => Complex) {
  checkSampleCount(samples)
  return Array.from(samples, (sample) => {
    if (sample?.impedanceOhms == null) throw new RangeError('Invalid impedance sample')
    const { frequency, impedanceOhms } = sample
    const complex = typeof impedanceOhms !== 'number'
    if (complex && (!Number.isFinite(impedanceOhms.re) || !Number.isFinite(impedanceOhms.im)))
      throw new RangeError('Invalid complex impedance sample')
    const scale = complex ? magnitude(impedanceOhms) : impedanceOhms
    if (!positive(frequency) || !positive(scale)) throw new RangeError('Invalid impedance sample')
    const predictedOhms = impedanceAt(frequency)
    const deltaOhms = complex ? sub(predictedOhms, impedanceOhms) : c(magnitude(predictedOhms) - impedanceOhms)
    const relativeError = magnitude(deltaOhms) / scale
    if (!Number.isFinite(relativeError)) throw new RangeError('Impedance residual exceeds numeric support')
    return { frequency, measuredOhms: impedanceOhms, predictedOhms,
      residualOhms: complex ? deltaOhms : deltaOhms.re, relativeError }
  })
}

function fitVector(samples: readonly ImpedanceSample[], impedanceAt: (frequency: number) => Complex): number[] {
  return impedanceResiduals(samples, impedanceAt).flatMap(({ measuredOhms, residualOhms }) => {
    if (typeof residualOhms === 'number') return [residualOhms / (measuredOhms as number)]
    const scale = magnitude(measuredOhms as Complex)
    return [residualOhms.re / scale, residualOhms.im / scale]
  })
}

type FitBound = FitRange & { initial: number }

function dot(a: readonly number[], b: readonly number[]): number {
  let sum = 0
  for (let i = 0; i < a.length; i++) sum += a[i]! * b[i]!
  return sum
}

/** Solve the damped normal equations by Cholesky factorization. */
function dampedStep(columns: number[][], residuals: number[], damping: number): number[] {
  const n = columns.length
  const factor = columns.map(() => Array<number>(n).fill(0))
  const intermediate: number[] = []
  for (let row = 0; row < n; row++) {
    for (let col = 0; col <= row; col++) {
      let value = dot(columns[row]!, columns[col]!)
      for (let k = 0; k < col; k++) value -= factor[row]![k]! * factor[col]![k]!
      if (row === col) value += damping * (dot(columns[row]!, columns[row]!) + 1e-12)
      factor[row]![col] = row === col ? Math.sqrt(value) : value / factor[col]![col]!
    }
    intermediate[row] = (-dot(columns[row]!, residuals) - dot(factor[row]!.slice(0, row), intermediate)) / factor[row]![row]!
  }
  const step: number[] = []
  for (let i = n - 1; i >= 0; i--) {
    let value = intermediate[i]!
    for (let j = i + 1; j < n; j++) value -= factor[j]![i]! * step[j]!
    step[i] = value / factor[i]![i]!
  }
  return step
}

function fitSettings(bounds: readonly FitBound[], options: ImpedanceFitOptions, replay: boolean) {
  // v0.2.0 accepted null option fields as defaults. Keep the original
  // request intact for certificate binding, but reject null in new fits.
  if (!replay && [options.maxIterations, options.tolerance, options.normalizedStepTolerance,
    options.maxRefinementSteps].some(x => x === null))
    throw new RangeError('Invalid impedance fit budget or tolerance')
  const maxIterations = options.maxIterations ?? 100
  const tolerance = options.tolerance ?? 1e-9
  const stepTolerance = options.normalizedStepTolerance ?? tolerance
  const maxRefinementSteps = options.maxRefinementSteps ?? 12
  if (!Number.isSafeInteger(maxIterations) || maxIterations < 1 || maxIterations > 500 ||
      !positive(tolerance) || tolerance >= 1 || !positive(stepTolerance) || stepTolerance >= 1 ||
      !Number.isSafeInteger(maxRefinementSteps) || maxRefinementSteps < 0 || maxRefinementSteps > 100)
    throw new RangeError('Invalid impedance fit budget or tolerance')
  if (bounds.some(({ min, max, initial }) => ![min, max, initial].every(Number.isFinite) ||
      min < 0 || !(max > min) || initial < min || initial > max))
    throw new RangeError('Invalid impedance fit bounds or initial guess')
  return { maxIterations, tolerance, stepTolerance, maxRefinementSteps }
}

type FitSettings = ReturnType<typeof fitSettings>
type FitModel = {
  kind: ImpedanceFitCertificate['kind']
  request: string
  /** Through v0.2.1 a request left out fields that its objects inherit. */
  releasedRequest(): string
  /** Whether an exponential duct section may need v0.2.1 enclosure fallback during replay. */
  hasExponentialDuct: boolean
  bounds: readonly FitBound[]
  settings: FitSettings
  evaluate(values: number[]): number[]
  /** The released form reproduces the exact diagnostics of certificates through v0.2.1. */
  enclose(values: readonly number[], released?: boolean): ReturnType<typeof evaluateImpedanceFit>
}

// Normalized coordinates span [0, 1]. Balance first-order truncation and
// roundoff so the probe bias does not dominate noisy near-stationary fits.
const probeStep = Math.sqrt(Number.EPSILON)

/** Bounded, local least-squares search with finite-difference trial steps. */
function searchFit({ bounds, evaluate, settings }: FitModel, fixedStep?: number) {
  const { maxIterations, tolerance, stepTolerance } = settings
  // With very tight bounds a normalized increment can disappear during
  // unpacking. Scale it to at least sqrt(epsilon) of the lower bound.
  const deltas = bounds.map(({ min, max }) => fixedStep ?? probeStep * Math.max(1, min / (max - min)))
  const unpack = (point: number[]) => point.map((x, i) => {
    const { min, max } = bounds[i]!
    return x === 1 ? max : min + x * (max - min)
  })
  const jacobian = (point: number[], residuals: number[]) => point.map((value, i) => {
    const delta = deltas[i]!
    const step = delta > 0.5 ? (value <= 0.5 ? 1 - value : -value) : (value + delta <= 1 ? delta : -delta)
    const probe = point.slice()
    probe[i] = value + step
    return evaluate(unpack(probe)).map((r, j) => (r - residuals[j]!) / step)
  })
  let point = bounds.map(({ min, max, initial }) => (initial - min) / (max - min))
  let residuals = evaluate(unpack(point))
  let cost = dot(residuals, residuals)
  let iterations = 0
  let damping = 1e-3
  // A rejected trial leaves the point unchanged, so its Jacobian still applies.
  let columns: number[][] | undefined
  for (; iterations < maxIterations; iterations++) {
    if (Math.sqrt(cost / residuals.length) <= tolerance) break
    columns ??= jacobian(point, residuals)
    const step = dampedStep(columns, residuals, damping)
    const candidate = point.map((value, i) => Math.max(0, Math.min(1, value + step[i]!)))
    if (candidate.every((value, i) => Math.abs(value - point[i]!) <= stepTolerance)) break
    const candidateResiduals = evaluate(unpack(candidate))
    const candidateCost = dot(candidateResiduals, candidateResiduals)
    if (candidateCost < cost) {
      point = candidate
      columns = undefined
      residuals = candidateResiduals
      cost = candidateCost
      damping = Math.max(damping / 3, 1e-9)
    } else damping *= 10
  }

  return { values: unpack(point), iterations, stoppedEarly: iterations < maxIterations,
    residuals, rms: Math.sqrt(cost / residuals.length),
    approximateJacobian: () => columns ?? jacobian(point, residuals) }
}

const refined: readonly ImpedanceFitStatus[] = ['residual-target', 'stationary', 'bound-constrained']

/** Certify the search endpoint. Finite-difference bias can stop a noisy fit just
 * short of the gradient tolerance, and steps clipped at a bound can use up the
 * budget. Continue either with Gauss-Newton steps from the enclosed Jacobian,
 * holding parameters whose gradient keeps them on a bound and releasing any
 * whose descent direction points into the box. Keep the original endpoint,
 * which replay can reproduce, unless a refined one is certified without a larger residual.
 */
function certifyEndpoint({ kind, request, bounds, settings: { tolerance, maxRefinementSteps }, enclose }: FitModel,
  start: number[], stoppedEarly: boolean, rms: number) {
  const certifyAt = (values: number[], floatingRms = 1) => {
    const enclosed = enclose(values)
    return { values, enclosed, refinementSteps: 0, ...certifyImpedanceFit(enclosed, kind, request, values, tolerance, stoppedEarly, floatingRms) }
  }
  const endpoint = enclosedOr(() => certifyAt(start, rms), undefined)
  if (!endpoint || (endpoint.status !== 'stalled' && endpoint.status !== 'iteration-limit')) return endpoint
  return enclosedOr(() => {
    let current = endpoint
    let refinementSteps = 0
    for (; refinementSteps < maxRefinementSteps && current.status === endpoint.status; refinementSteps++) {
      const { values, enclosed: { columns, errors } } = current
      const errorMid = errors.map(midpoint)
      const free = values.flatMap((value, i) => {
        if (value > bounds[i]!.min && value < bounds[i]!.max) return [i]
        const gradient = dot(columns[i]!.map(midpoint), errorMid)
        return (value === bounds[i]!.min ? gradient < 0 : gradient > 0) ? [i] : []
      })
      const step = dampedStep(free.map((i) => columns[i]!.map(midpoint)), errorMid, 0)
      const next = values.slice()
      for (const [k, i] of free.entries()) {
        const { min, max } = bounds[i]!
        next[i] = Math.max(min, Math.min(max, values[i]! + step[k]! * (max - min)))
      }
      current = certifyAt(next)
    }
    return refined.includes(current.status) && current.enclosed.rms.lo <= endpoint.enclosed.rms.hi
      ? { ...current, refinementSteps } : endpoint
  }, endpoint)
}

function fitParameters<Parameter extends string>(names: readonly Parameter[], model: FitModel) {
  const { bounds, settings: { tolerance } } = model
  const search = searchFit(model)
  const { iterations, stoppedEarly, residuals, rms, approximateJacobian } = search
  const endpoint = certifyEndpoint(model, search.values, stoppedEarly, rms)
  const values = endpoint?.values ?? search.values
  const activeBounds = values.flatMap<{ parameter: Parameter; bound: 'min' | 'max' }>((value, i) => {
    if (value === bounds[i]!.min) return [{ parameter: names[i]!, bound: 'min' }]
    if (value === bounds[i]!.max) return [{ parameter: names[i]!, bound: 'max' }]
    return []
  })
  const columns = endpoint?.enclosed.columns.map((column) => column.map(midpoint)) ?? approximateJacobian()
  const { certificate, status, rmsRelativeError, projectedGradient, sensitivityRank } = endpoint ??
    approximateDiagnostics(values, bounds, columns, residuals, rms, tolerance, stoppedEarly)
  const uncertainty = status === 'poorly-identified' ? null
    : fitUncertainty(names, bounds, values, columns, rmsRelativeError)
  return { uncertainty, values, iterations, refinementSteps: endpoint?.refinementSteps ?? 0, activeBounds, certificate, status, rmsRelativeError, projectedGradient, sensitivityRank,
    converged: status === 'residual-target' || status === 'stationary' }
}

export interface ImpedanceFitUncertainty<Parameter extends string> {
  /** Residual rows minus parameters that are not on a bound. */
  degreesOfFreedom: number
  /** Standard error and 95% range of each parameter that is not on a bound.
   * A range can extend beyond the fit bounds.
   */
  parameters: { parameter: Parameter; standardError: number; lower95: number; upper95: number }[]
  /** Correlation matrix in the same order. */
  correlations: number[][]
}

/** Linearized covariance s²(JᵀJ)⁻¹ at the fitted point, holding parameters on a bound. */
function fitUncertainty<Parameter extends string>(names: readonly Parameter[], bounds: readonly FitBound[],
  values: readonly number[], columns: readonly (readonly number[])[], rms: number): ImpedanceFitUncertainty<Parameter> | null {
  const free = values.flatMap((value, i) => value > bounds[i]!.min && value < bounds[i]!.max ? [i] : [])
  const rows = columns[0]!.length
  const degreesOfFreedom = rows - free.length
  if (free.length === 0 || degreesOfFreedom <= 0) return null
  // Orthonormalize the Jacobian columns and apply the same steps to the
  // identity. The transformed identity C satisfies (JᵀJ)⁻¹ = C Cᵀ.
  const basis: { column: number[]; change: number[] }[] = []
  for (const [k, i] of free.entries()) {
    let column = [...columns[i]!]
    let change = free.map((_, j): number => j === k ? 1 : 0)
    for (const previous of basis) {
      const projection = dot(previous.column, column)
      column = column.map((value, row) => value - projection * previous.column[row]!)
      change = change.map((value, j) => value - projection * previous.change[j]!)
    }
    const length = Math.sqrt(dot(column, column))
    basis.push({ column: column.map((value) => value / length), change: change.map((value) => value / length) })
  }
  const covariance = free.map((_, i) => free.map((_, j) =>
    basis.reduce((sum, { change }) => sum + change[i]! * change[j]!, 0)))
  const deviations = covariance.map((row, i) => Math.sqrt(row[i]!))
  const scale = rms * Math.sqrt(rows / degreesOfFreedom)
  const coverage = studentQuantile95(degreesOfFreedom)
  const parameters = free.map((i, k) => {
    const standardError = scale * deviations[k]! * (bounds[i]!.max - bounds[i]!.min)
    return { parameter: names[i]!, standardError,
      lower95: values[i]! - coverage * standardError, upper95: values[i]! + coverage * standardError }
  })
  if (!deviations.every(positive) || parameters.some(({ standardError, lower95, upper95 }) =>
      ![standardError, lower95, upper95].every(Number.isFinite)))
    return null
  return {
    degreesOfFreedom,
    parameters,
    correlations: covariance.map((row, i) => row.map((value, j) =>
      i === j ? 1 : Math.max(-1, Math.min(1, value / deviations[i]! / deviations[j]!)))),
  }
}

function approximateDiagnostics(values: readonly number[], bounds: readonly FitBound[], columns: number[][],
  residuals: number[], rmsRelativeError: number, tolerance: number, stepStalled: boolean) {
  let active = false
  const projectedGradient = Math.max(...columns.map((column, i) => {
    const gradient = dot(column, residuals) / residuals.length
    if (values[i] === bounds[i]!.min) {
      active = true
      return Math.max(0, -gradient)
    }
    if (values[i] === bounds[i]!.max) {
      active = true
      return Math.max(0, gradient)
    }
    return Math.abs(gradient)
  }))
  const sensitivityRank = localSensitivityRank(columns, residuals.length)
  const status = classifyImpedanceFit(sensitivityRank === bounds.length,
    rmsRelativeError <= tolerance, projectedGradient <= tolerance, active, stepStalled)
  return { status, rmsRelativeError, projectedGradient, sensitivityRank, certificate: undefined }
}

/** Pivoted QR rank estimate on the normalized coordinate Jacobian. */
function localSensitivityRank(columns: number[][], rows: number): number {
  const pending = [...columns]
  const energy = (column: number[]) => dot(column, column)
  const minimum = Math.max(rows * 1e-14, Math.max(...columns.map(energy)) * 1e-12)
  let rank = 0
  while (pending.length > 0) {
    const pivot = pending.reduce((a, b) => energy(a) >= energy(b) ? a : b)
    const lengthSquared = energy(pivot)
    if (!(lengthSquared > minimum)) break
    pending.splice(pending.indexOf(pivot), 1)
    const basis = pivot.map((value) => value / Math.sqrt(lengthSquared))
    for (const [i, column] of pending.entries()) {
      const projection = dot(basis, column)
      pending[i] = column.map((value, row) => value - projection * basis[row]!)
    }
    rank += 1
  }
  return rank
}

const driverKeys = ['fsHz', 'vasM3', 'qes', 'qms', 'reOhms', 'leHenries'] as const
export type DriverFitParameter = typeof driverKeys[number] | CoilBranchKey

export interface DriverImpedanceFit extends ImpedanceFitOptions {
  initial: ThieleSmallDriver
  medium: Medium
  freeAir: readonly ImpedanceSample[]
  perturbed: { condition: Exclude<DriverMeasurementCondition, { kind: 'free-air' }>; samples: readonly ImpedanceSample[] }
  /** Bounds on l2Henries, r2Ohms, or k2SemiHenries also select that element for
   * fitting. It must be present in the initial driver. Others stay fixed.
   */
  bounds?: Partial<Record<DriverFitParameter, { min: number; max: number }>>
}

function driverFitModel(source: DriverImpedanceFit, replay = false) {
  const options = snapshotDriverFit(source)
  const { initial, medium, freeAir, perturbed } = options
  if (perturbed?.condition?.kind !== 'added-mass' && perturbed?.condition?.kind !== 'sealed-box')
    throw new RangeError('The second sweep requires an added-mass or sealed-box condition')
  if ([freeAir, perturbed.samples].some((samples) => distinctFrequencies(samples) < 4))
    throw new RangeError('Each driver sweep requires at least four distinct frequencies')
  const bounds = driverKeys.map((key) => ({
    ...(options.bounds?.[key] ?? (key === 'leHenries'
      ? { min: 0, max: Math.max(initial.leHenries * 4, 0.002) }
      : { min: initial[key] / 4, max: initial[key] * 4 })),
    initial: initial[key],
  }))
  const branchKeys = coilBranchKeys.filter((key) => options.bounds?.[key])
  for (const key of branchKeys) {
    const value = initial[key]
    if (value === undefined) throw new RangeError('A fitted coil element requires an initial value')
    bounds.push({ ...options.bounds![key]!, initial: value })
  }
  if (bounds.some(({ min }, i) => driverKeys[i] !== 'leHenries' && !positive(min))) throw new RangeError('Driver parameter bounds must be positive')
  const withParameters = (values: readonly number[]): ThieleSmallDriver => ({ ...initial,
    fsHz: values[0]!, vasM3: values[1]!, qes: values[2]!, qms: values[3]!,
    reOhms: values[4]!, leHenries: values[5]!,
    ...Object.fromEntries(branchKeys.map((key, i) => [key, values[6 + i]!])),
  })
  return {
    kind: 'driver', keys: [...driverKeys, ...branchKeys] as DriverFitParameter[], request: impedanceFitRequest(options),
    releasedRequest: () => impedanceFitRequest(source), hasExponentialDuct: false,
    bounds, settings: fitSettings(bounds, options, replay), withParameters,
    residuals(driver: ThieleSmallDriver) {
      return {
        freeAirResiduals: impedanceResiduals(freeAir, createDriverImpedance(driver, medium)),
        perturbedResiduals: impedanceResiduals(perturbed.samples, createDriverImpedance(driver, medium, perturbed.condition)),
      }
    },
    evaluate(values) {
      const driver = withParameters(values)
      return [...fitVector(freeAir, createDriverImpedance(driver, medium)),
        ...fitVector(perturbed.samples, createDriverImpedance(driver, medium, perturbed.condition))]
    },
    enclose(values) {
      return evaluateImpedanceFit(driverFitSweeps(initial, medium, freeAir, perturbed.condition, perturbed.samples,
        bounds, values, branchKeys), bounds, values)
    },
  } satisfies FitModel & { keys: DriverFitParameter[]; withParameters: typeof withParameters; residuals: (driver: ThieleSmallDriver) => unknown }
}

/** Fit six T/S inputs, and any selected coil elements, with fixed Sd using paired free-air and perturbation sweeps. */
export function fitDriverImpedance(options: DriverImpedanceFit) {
  const model = driverFitModel(options)
  const { values, ...fit } = fitParameters(model.keys, model)
  const driver = model.withParameters(values)
  return { ...fit, driver, ...model.residuals(driver) }
}

export type EnclosureFitParameter = 'volumeM3' | 'leakageQuality' | 'absorptionQuality' | 'portQuality' | 'effectiveLengthM' | 'radiatorMassKg'

function enclosureFitModel(source: CircuitInput, measured: readonly ImpedanceSample[],
  ranges: readonly EnclosureFitRange[], settings: ImpedanceFitOptions, replay = false) {
  const initial = snapshotCircuit(source)
  const samples = snapshotSamples(measured)
  const parameters = snapshotFitRanges(ranges)
  const options = snapshotFitOptions(settings)
  if (!Array.isArray(parameters)) throw new RangeError('Supply an array of enclosure fit parameters')
  const keys = Array.from(parameters, (range: EnclosureFitRange) => {
    if (range == null) throw new RangeError('Missing enclosure fit parameter')
    return range.parameter
  })
  if (!keys.length || new Set(keys).size !== keys.length || (keys.includes('leakageQuality') && keys.includes('absorptionQuality')) ||
      distinctFrequencies(samples) <= keys.length)
    throw new RangeError('Select distinct, identifiable enclosure parameters and supply enough frequencies')
  const initialValues: Record<EnclosureFitParameter, number | undefined> = {
    volumeM3: initial.volumeM3, leakageQuality: initial.leakageQuality, absorptionQuality: initial.absorptionQuality,
    portQuality: initial.port?.quality, effectiveLengthM: initial.port?.ductPath ? undefined : initial.port?.effectiveLengthM,
    radiatorMassKg: initial.passiveRadiator?.movingMassKg,
  }
  const bounds = parameters.map(({ parameter, min, max }: EnclosureFitRange) => {
    const value = initialValues[parameter]
    if (value === undefined || !positive(min)) throw new RangeError('Parameter requires a positive bound and matching enclosure geometry')
    return { min, max, initial: value }
  })
  const withParameters = (values: readonly number[]): CircuitInput => {
    const result = { ...initial }
    for (const [i, key] of keys.entries()) {
      const value = values[i]!
      if (key === 'portQuality') result.port = { ...result.port!, quality: value }
      else if (key === 'effectiveLengthM') result.port = { ...result.port!, effectiveLengthM: value }
      else if (key === 'radiatorMassKg') result.passiveRadiator = { ...result.passiveRadiator!, movingMassKg: value }
      else result[key] = value
    }
    return result
  }
  return {
    kind: 'enclosure', request: impedanceFitRequest(initial, samples, parameters, options),
    releasedRequest: () => impedanceFitRequest(source, measured, ranges, settings),
    hasExponentialDuct: Array.isArray(initial.port?.ductPath?.sections) &&
      initial.port.ductPath.sections.some((section) => section?.profile === 'exponential'),
    bounds, settings: fitSettings(bounds, options, replay), keys, withParameters,
    residuals(input: CircuitInput) {
      return impedanceResiduals(samples, createCircuitImpedance(input))
    },
    evaluate(values) {
      return fitVector(samples, createCircuitImpedance(withParameters(values)))
    },
    enclose(values, released) {
      return evaluateImpedanceFit(enclosureFitSweeps(initial, samples, keys, bounds, values, released), bounds, values)
    },
  } satisfies FitModel & { keys: typeof keys; withParameters: typeof withParameters; residuals: (input: CircuitInput) => unknown }
}

/** Fit caller-selected enclosure parameters while holding the driver and other inputs fixed. */
export function fitEnclosureImpedance(initial: CircuitInput, samples: readonly ImpedanceSample[],
  parameters: readonly EnclosureFitRange[], options: ImpedanceFitOptions = {}) {
  const model = enclosureFitModel(initial, samples, parameters, options)
  const { values, ...fit } = fitParameters(model.keys, model)
  const input = model.withParameters(values)
  return { ...fit, input, residuals: model.residuals(input) }
}

function verifyFit(model: FitModel, certificate: Readonly<ImpedanceFitCertificate>): boolean {
  if (!matchesImpedanceFit(certificate, model.kind, model.request, model.bounds) &&
      !matchesImpedanceFit(certificate, model.kind, model.releasedRequest(), model.bounds)) return false
  // Reuse the public model's input and sample validation before exact replay.
  model.evaluate(model.bounds.map(({ initial }) => initial))
  const stoppedEarly = () => {
    // Version 1 certificates predate the smaller probe. A stopped endpoint
    // must match an actual search trajectory and its recorded stop reason.
    const changed = model.bounds.some(({ min, max }) => min > max - min)
    for (const delta of changed ? [undefined, 1e-5, probeStep] : [undefined, 1e-5]) {
      let search
      try {
        search = searchFit(model, delta)
      } catch (error) {
        // A probe can leave the numeric domain on one trajectory only.
        // Input and endpoint validation above still apply to every attempt.
        if (error instanceof RangeError) continue
        throw error
      }
      if (search.stoppedEarly === (certificate.status === 'stalled') &&
          search.values.every((value, i) => value === certificate.values[i]))
        return search.stoppedEarly
    }
    throw new RangeError('Certificate endpoint or stop reason differs from the search')
  }
  const forms = model.hasExponentialDuct ? [false, true] : [false]
  return forms.some((released) => enclosedOr(() => replayImpedanceFit(
    model.enclose(certificate.values, released), certificate, model.settings.tolerance, stoppedEarly), false))
}

/** Replay a driver fit certificate against its original request. */
export function verifyDriverImpedanceFitCertificate(options: DriverImpedanceFit,
  certificate: Readonly<ImpedanceFitCertificate>): boolean {
  try {
    return verifyFit(driverFitModel(options, true), certificate)
  } catch {
    return false
  }
}

/** Replay an enclosure fit certificate against its original request. */
export function verifyEnclosureImpedanceFitCertificate(initial: CircuitInput, samples: readonly ImpedanceSample[],
  parameters: readonly EnclosureFitRange[], certificate: Readonly<ImpedanceFitCertificate>,
  options: ImpedanceFitOptions = {}): boolean {
  try {
    return verifyFit(enclosureFitModel(initial, samples, parameters, options, true), certificate)
  } catch {
    return false
  }
}
