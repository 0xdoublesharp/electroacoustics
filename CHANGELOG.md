# Changelog

All notable changes to `@0xdoublesharp/electroacoustics` are documented in this file.
This project follows [Semantic Versioning](https://semver.org/).

## [0.3.0] - 2026-12-23

### Added

- Drivers can include a lossy voice-coil branch with `l2Henries`, `r2Ohms`, and the semi-inductance `k2SemiHenries`. The circuit, band headroom, sensitivity analysis, impedance fits, and Lean replay support it. Driver fits estimate the elements that have bounds.
- Impedance fits report `uncertainty`: standard errors, 95% ranges, and correlations of the fitted parameters.
- `boundMinimumImpedance` certifies the lowest impedance magnitude over a band, with `verifyMinimumImpedanceCertificate` and Lean replay.
- `ventedFlatAlignment` and `passiveRadiatorFlatAlignment` size maximally flat enclosures with leakage, absorption, port, and radiator losses.
- `refineResponseSummary` and `groupDelayMsAt` evaluate cutoffs, extrema, and group delay between the sweep samples. `createFilteredCircuit` evaluates a filtered circuit at any frequency.
- Lean proofs cover the outward rounding step, fast complex division, and fast EQ evaluation under stated error-free transformation assumptions, the shortcut for flat EQ stages, and skipping airspeed refinement when another limit dominates.

### Fixed

- Group delay stays accurate when a solved duct tuning lands within roundoff of a requested landmark or band edge. Phase roundoff between the two samples could previously add errors above 100 ms at that frequency and distort `maxGroupDelayMs`.
- Impedance fits to noisy measurements no longer stop as `stalled` just short of the gradient tolerance, or as `iteration-limit` with a parameter on its bound. The solver finishes them with the exact-model Jacobian, holding parameters whose gradient keeps them on a bound and releasing any whose descent direction points into the box. The new `maxRefinementSteps` option (default 12) limits these steps, and `refinementSteps` reports them. They also follow a search that ends at an explicit `maxIterations` or `normalizedStepTolerance`. Set `maxRefinementSteps: 0` to keep that endpoint, as in earlier releases.
- Fits with exponential duct sections can certify the default gradient tolerance. A coarse enclosure of `log 2` left many at `stalled`.
- `boundDuctPathTuning` resolves short, steep exponential flares that previously returned `unresolved` at the default tolerance.
- Bounds for exponential sections are tighter in the runtime and the Lean model. Certificates from earlier releases still replay in the runtime.
- Circuit, sweep, band headroom, alignment, and fit functions snapshot their inputs consistently, including inherited fields such as class getters, and evaluate legacy certificate fallback serialization lazily.
- `massControlledSplDb` validates its driver, medium, drive, wiring, and radiation parameters. Malformed duct section lists, digital filter stage lists, and oversized fit sample arrays throw `RangeError` consistently.
- Narrow or high-Q EQ stages close to Nyquist evaluate around their center with a tighter dyadic π bracket, where they previously threw a range error.
- `biquadTransfer` evaluates many coefficients and sample rates outside the range of the dyadic format. It previously threw a range error for some and rounded some tiny responses to zero.
- `analyzeBandOutputLimit` fails fast with `numeric-range` on extreme negative filter gains instead of subdividing to frequency resolution.

### Performance

- Sweeps and output limits with digital EQ run several times faster. `sweepCircuit`, `analyzeOutputLimit`, and `analyzeFilteredVoltageLimit` design parametric EQ stages once per call, and `biquadTransfer` checks its error bound with binary64 enclosures while using dyadic arithmetic near nulls. Results can differ from earlier releases by a few parts in 10^15 for typical EQ stages and stay within the documented bound.
- Band headroom for distributed ducts stops refining port airspeed once another limit is known to dominate, and band and duct solvers reuse their dyadic span bounds during certificate self-verification.
- Unfiltered sweeps, band headroom, duct bounds, lossless vented flat alignments, sensitivity analysis, and impedance fits that converge without refinement run faster. Fits that need refinement take longer than the search alone. Complex division resolves ordinary quotients in error-bounded double-double arithmetic and uses exact integers near rounding boundaries. Enclosures hoist frequency-independent constants, impedance certification exploits Gram-matrix symmetry and limits exponential-duct replay fallback to exponential ducts, and impedance fits keep the Jacobian after a rejected step.

## [0.2.1] - 2026-12-11

### Fixed

- Narrow bass EQ works at its center frequency at high sample rates. Stable biquads with identical numerator and denominator coefficients cancel before band subdivision and certificate replay.
- Duct speed and Mach calculations capture standing-wave peaks near section ends, including when pressure and flow are very large.
- Adaptive sweeps keep requested band edges exact without letting nearly coincident samples distort group delay. Intervals with no representable midpoint no longer count as unfinished.
- Impedance fits use smaller trial steps for noisy measurements and scale them for tight bounds. Version 1 certificates retain their original defaults and search steps during replay, even if a newer trial exceeds the numerical range.
- Group delay, ripple, and operating ratios report range errors for unrepresentable results.

### Input validation

- Omit optional impedance fit settings to use their defaults. New fits reject explicit `null` settings, malformed measurements, and invalid perturbations.
- Response summaries reject unknown reference kinds. Sensitivity analysis rejects frequency grids that collapse to duplicate values.

### Performance

- Circuit sweeps use smaller integers for exact complex division and reuse filter angles and duct transfers. Enclosure impedance fits skip radiation and airspeed calculations.

## [0.2.0] - 2026-11-23

### Added

- **Continuous-band headroom certification** (`analyzeBandOutputLimit`, `verifyBandOutputCertificate`, `BandOutputCertificate`): encloses the single-tone voltage ceiling across a closed frequency band `[minHz, maxHz]` with a 0.1 dB default error bound for sealed, lumped-vented, passive-radiator, and general distributed-duct enclosures (including tapered and multi-section ducts with mouth corrections, junction inertances, and reactive boundary-layer factors). Returns JSON-serializable, 160-bit dyadically self-verified certificates on `resolved` results and dyadically verified partial bounds on `unresolved` results.
- **Certified distributed-duct tuning and peak airspeed bounds** (`boundDuctPathTuning`, `verifyDuctTuningCertificate`, `DuctTuningCertificate`, `boundDuctPathPeakVelocityRatio`, `verifyDuctPeakVelocityCertificate`, `DuctPeakVelocityCertificate`): enclose the first positive pole-free physical tuning (with earlier-root exclusion back to DC) and the peak particle speed across every section interior and junction, with JSON-serializable 160-bit dyadic certificates.
- **Certified impedance-fit diagnostics** (`ImpedanceFitStatus`, `ImpedanceFitCertificate`, `verifyDriverImpedanceFitCertificate`, `verifyEnclosureImpedanceFitCertificate`): computes exact 160-bit forward-mode dual-dyadic residuals, Jacobian, projected KKT gradient, and preconditioned Gram-matrix full-rank or weak-direction witnesses to classify fits as `residual-target`, `stationary`, `bound-constrained`, `poorly-identified`, `stalled`, or `iteration-limit`.
- **Lean 4 formal verification and installed-archive replay** (`npm run verify:formal`, `scripts/replay-band-certificate.mjs`, `scripts/replay-duct-certificate.mjs`, `scripts/replay-fit-certificate.mjs`, `verification/lean/`): 17 Lean library modules (629 audited theorems) plus `ElectroacousticsReplay` (24 axiom checks), verifying all eight certificate classes extracted from the installed npm archive via `decide +kernel` using only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Solver accuracy contracts & high-precision validation** (`docs/CONTRACTS.md`, `src/highPrecision.test.ts`): documents exact domains, units, numerical guarantees, failure modes, and proof boundaries for all 99 public functions and types, validated against independent BigInt/RK4 references and three published measured-box impedance fixtures.

### Changed

- **`solveDuctLengthForTuning`** now accepts an optional `maxIterations` budget (1–200, default 80), returns `bracket` and `iterations` on every result, reserves `status: 'root'` strictly for brackets with `high - low <= toleranceM`, and reports `'budget-exhausted'` or `'resolution-limit'` on early stops.
- **`fitDriverImpedance` and `fitEnclosureImpedance`** now accept `normalizedStepTolerance` and return `status`, `activeBounds`, `projectedGradient`, `sensitivityRank`, and an optional self-verified `certificate`.

### Fixed

- **Complex division underflow, overflow, and rounding** (`div`, `reciprocal`): replaced floating-point complex division with exact integer-scaled arithmetic and ties-to-even binary64 rounding, throwing `RangeError` on true overflow instead of returning nonfinite results or underflowing subnormals.
- **SPL overflow to `Infinity` at extreme pressure scales** (`createCircuit`, `sweepCircuit`): moved pressure scaling into log space so extreme pressure ratios remain finite across the binary64 range.
- **Biquad transfer cancellation near DC, Nyquist, and unit-circle poles** (`biquadTransfer`): switched to 160-bit dyadic centered versine arithmetic with exact `2 * frequencyHz > sampleRateHz` Nyquist validation, guaranteeing per-component error `≤ 2^-40 × max(1, |exact|)` or throwing `RangeError`.
- **Silent nonfinite results in frequency and passive-radiator resonance** (`createCircuit`, `createDriverImpedance`, `passiveRadiatorResonanceHz`): added finite angular-frequency guards and split square-root evaluation to avoid spurious overflow.
- **False `'root'` reporting in `solveDuctLengthForTuning`**: prevented returning `'root'` when bisection stopped before satisfying `toleranceM`.
- **Impedance-fit upper-bound drift and status classification**: pinned normalized `x === 1` unpacking directly to `max` and replaced the finite-difference convergence heuristic with certified dual-dyadic diagnostics.
- **Between-sample headroom overstatement**: closed the reproduced 36% sampled-grid overstatement on narrow EQ peaks with continuous-band interval refinement.

## [0.1.0] - 2026-11-23

### Added

- Initial release of `@0xdoublesharp/electroacoustics` with dependency-free ESM and TypeScript declarations for sealed, lumped-vented, distributed-duct, and passive-radiator enclosures, analog/digital filters, adaptive sweeps, response summaries, operating-limit analysis, sensitivity analysis, and impedance fitting.
