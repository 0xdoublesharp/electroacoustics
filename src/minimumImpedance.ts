import {
  analyzeBandOutputLimit, verifyBandOutputCertificate, type BandOutputCertificate, type BandOutputLimit,
  type BandOutputLimitOptions,
} from './bandOutputLimit.js'
import type { CircuitInput } from './circuit.js'

export interface MinimumImpedanceOptions {
  minHz: number
  maxHz: number
  /** Maximum certified (upper − lower)/lower. Default 0.001. */
  relativeTolerance?: number
  /** Maximum number of interval bisections. Default 2048. */
  maxSplits?: number
}

export interface MinimumImpedanceBound {
  status: 'resolved' | 'unresolved'
  /** No frequency in the band has a smaller impedance magnitude. */
  lowerOhms: number | null
  /** The impedance magnitude at some frequency in the band is no larger. */
  upperOhms: number | null
  splits: number
  reason: BandOutputLimit['reason']
  certificate?: BandOutputCertificate
}

const dbPerRelative = 20 / Math.LN10

/** The greatest voltage that keeps the amplifier current at or below 1 A over
 * the band is numerically the minimum terminal impedance magnitude.
 */
function currentLimit(options: Readonly<MinimumImpedanceOptions>): BandOutputLimitOptions {
  const { minHz, maxHz, relativeTolerance = 0.001, maxSplits } = options
  // Scaling would convert a string or boolean to a number.
  if (!Number.isFinite(relativeTolerance) || relativeTolerance <= 0)
    throw new RangeError('Minimum impedance requires a positive relative tolerance')
  return { minHz, maxHz, maxAmplifierCurrentRms: 1,
    toleranceDb: Math.min(relativeTolerance * dbPerRelative, Number.MAX_VALUE),
    ...(maxSplits === undefined ? {} : { maxSplits }) }
}

/** Enclose the minimum terminal impedance magnitude over a closed band. */
export function boundMinimumImpedance(input: CircuitInput, options: Readonly<MinimumImpedanceOptions>): MinimumImpedanceBound {
  const { status, safeInputVoltageRms, upperInputVoltageRms, splits, reason, certificate } =
    analyzeBandOutputLimit(input, currentLimit(options))
  return { status: status === 'resolved' ? status : 'unresolved', lowerOhms: safeInputVoltageRms,
    upperOhms: upperInputVoltageRms, splits, reason, ...(certificate ? { certificate } : {}) }
}

/** Replay a minimum-impedance certificate against its original request. */
export function verifyMinimumImpedanceCertificate(input: CircuitInput, options: Readonly<MinimumImpedanceOptions>,
  certificate: Readonly<BandOutputCertificate>): boolean {
  try {
    return verifyBandOutputCertificate(input, currentLimit(options), certificate)
  } catch {
    return false
  }
}
