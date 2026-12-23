module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Algebra.Order.Round
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

/-! Rounding to nearest with 53-bit significands, and the runtime algorithms
that rely on it. The tie rule is arbitrary. Overflow is outside the model
because the runtime rejects nonfinite results. -/

namespace Electroacoustics.Rounding

/-- A 53-bit significand with an unlimited exponent. -/
def IsBinary53 (x : ℝ) : Prop := ∃ m e : ℤ, |m| < 2 ^ 53 ∧ x = m * (2 : ℝ) ^ e

/-- Binary64 values, including subnormals, without the overflow threshold. -/
def IsBinary64 (x : ℝ) : Prop := ∃ m e : ℤ, |m| < 2 ^ 53 ∧ -1074 ≤ e ∧ x = m * (2 : ℝ) ^ e

/-- `r` rounds every real number to a nearest member of `F`. -/
structure Nearest (F : ℝ → Prop) (r : ℝ → ℝ) : Prop where
  member : ∀ x, F (r x)
  nearest : ∀ x y, F y → |r x - x| ≤ |y - x|

variable {F : ℝ → Prop} {r : ℝ → ℝ}

theorem Nearest.exact (h : Nearest F r) {x : ℝ} (hx : F x) : r x = x := by
  have := h.nearest x x hx
  rw [sub_self, abs_zero] at this
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm this (abs_nonneg _)))

theorem Nearest.mono (h : Nearest F r) {x y : ℝ} (hxy : x ≤ y) : r x ≤ r y := by
  by_contra! reversed
  have left := h.nearest x (r y) (h.member y)
  have right := h.nearest y (r x) (h.member x)
  have hx : r x + r y ≤ 2 * x := by
    rcases abs_cases (r x - x) with ⟨e₁, _⟩ | ⟨e₁, _⟩ <;>
      rcases abs_cases (r y - x) with ⟨e₂, _⟩ | ⟨e₂, _⟩ <;> rw [e₁, e₂] at left <;> linarith
  have hy : 2 * y ≤ r x + r y := by
    rcases abs_cases (r y - y) with ⟨e₁, _⟩ | ⟨e₁, _⟩ <;>
      rcases abs_cases (r x - y) with ⟨e₂, _⟩ | ⟨e₂, _⟩ <;> rw [e₁, e₂] at right <;> linarith
  have equal : x = y := by linarith
  rw [equal] at reversed
  exact lt_irrefl _ reversed

/-- Every real that rounds to `v` lies at or below any greater member of the
    grid. An interval endpoint only needs some greater value, not the successor. -/
theorem Nearest.le_of_lt (h : Nearest F r) {x w : ℝ} (hw : F w) (above : r x < w) : x ≤ w := by
  by_contra! outside
  have := h.nearest x w hw
  rw [abs_of_neg (by linarith), abs_of_neg (by linarith)] at this
  linarith

theorem Nearest.ge_of_gt (h : Nearest F r) {x w : ℝ} (hw : F w) (below : w < r x) : w ≤ x := by
  by_contra! outside
  have := h.nearest x w hw
  rw [abs_of_pos (by linarith), abs_of_pos (by linarith)] at this
  linarith

private theorem carry {m e : ℤ} (hm : |m| ≤ 2 ^ 53) :
    ∃ n k : ℤ, |n| < 2 ^ 53 ∧ e ≤ k ∧ (m : ℝ) * (2 : ℝ) ^ e = n * (2 : ℝ) ^ k := by
  rcases hm.lt_or_eq with small | large
  · exact ⟨m, e, small, le_rfl, rfl⟩
  · have double : (2 : ℝ) ^ (e + 1) = 2 * (2 : ℝ) ^ e := by
      rw [zpow_add₀ (by norm_num), zpow_one, mul_comm]
    rcases (abs_eq (by positivity)).mp large with rfl | rfl
    · exact ⟨2 ^ 52, e + 1, by norm_num, by omega, by rw [double]; push_cast; ring⟩
    · exact ⟨-2 ^ 52, e + 1, by norm_num, by omega, by rw [double]; push_cast; ring⟩

theorem binary64_of_le {m e : ℤ} (hm : |m| ≤ 2 ^ 53) (he : -1074 ≤ e) :
    IsBinary64 (m * (2 : ℝ) ^ e) := by
  obtain ⟨n, k, hn, hk, equal⟩ := carry (e := e) hm
  exact ⟨n, k, hn, he.trans hk, equal⟩

theorem binary53_of_le {m e : ℤ} (hm : |m| ≤ 2 ^ 53) : IsBinary53 (m * (2 : ℝ) ^ e) := by
  obtain ⟨n, k, hn, _, equal⟩ := carry (e := e) hm
  exact ⟨n, k, hn, equal⟩

/-- A value in the binade starting at `2 ^ n` is a multiple of `2 ^ (n - 52)`. -/
private theorem binade_units {v : ℝ} {n : ℤ} (hv : IsBinary64 v) (lower : (2 : ℝ) ^ n ≤ |v|)
    (upper : |v| < (2 : ℝ) ^ (n + 1)) :
    ∃ m : ℤ, |m| < 2 ^ 53 ∧ v = m * (2 : ℝ) ^ (n - 52) := by
  obtain ⟨m, e, hm, _, rfl⟩ := hv
  have size : |(m : ℝ) * (2 : ℝ) ^ e| = |(m : ℝ)| * (2 : ℝ) ^ e := by
    rw [abs_mul, abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) e)]
  have hmr : |(m : ℝ)| < (2 : ℝ) ^ (53 : ℤ) := by exact_mod_cast hm
  have fine : n - 52 ≤ e := by
    by_contra! coarse
    have : (2 : ℝ) ^ n < (2 : ℝ) ^ (53 + e) := by
      rw [zpow_add₀ (by norm_num)]
      exact (lower.trans_eq size).trans_lt (mul_lt_mul_of_pos_right hmr (by positivity))
    have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp this
    omega
  obtain ⟨k, hk⟩ := Int.le.dest fine
  have value : (m : ℝ) * (2 : ℝ) ^ e = ((m * 2 ^ k : ℤ) : ℝ) * (2 : ℝ) ^ (n - 52) := by
    rw [← hk, zpow_add₀ (by norm_num), zpow_natCast]
    push_cast
    ring
  refine ⟨m * 2 ^ k, ?_, value⟩
  rw [value, abs_mul, abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) (n - 52)),
    show n + 1 = 53 + (n - 52) by ring, zpow_add₀ (by norm_num)] at upper
  have := lt_of_mul_lt_mul_right upper (by positivity)
  exact_mod_cast this

/-- The constant in `interval.ts`: `2^-53 (1 + 2^-52)`. -/
def adjacent : ℝ := (2 : ℝ) ^ (-53 : ℤ) * (1 + (2 : ℝ) ^ (-52 : ℤ))

/-- Adding the rounded increment to a binary64 value of size at least `2^-960`
    and rounding to nearest gives a strictly greater binary64 value. -/
theorem up_exceeds (h : Nearest IsBinary64 r) {v : ℝ} (hv : IsBinary64 v)
    (size : (2 : ℝ) ^ (-960 : ℤ) ≤ |v|) : v < r (v + r (|v| * adjacent)) := by
  obtain ⟨n, lower, upper⟩ := exists_mem_Ico_zpow
    ((zpow_pos (by norm_num : (0 : ℝ) < 2) _).trans_le size) (by norm_num : (1 : ℝ) < 2)
  have hn : -960 ≤ n := by
    have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp (size.trans_lt upper)
    omega
  obtain ⟨m, hm, value⟩ := binade_units hv lower upper
  have split (k : ℤ) : (2 : ℝ) ^ (n - k) = (2 : ℝ) ^ n * (2 : ℝ) ^ (-k) := by
    rw [sub_eq_add_neg, zpow_add₀ (by norm_num)]
  have next : IsBinary64 (v + (2 : ℝ) ^ (n - 52)) := by
    have : v + (2 : ℝ) ^ (n - 52) = ((m + 1 : ℤ) : ℝ) * (2 : ℝ) ^ (n - 52) := by
      rw [value]; push_cast; ring
    rw [this]
    exact binary64_of_le (by rw [abs_lt] at hm; rw [abs_le]; omega) (by omega)
  have increment : (2 : ℝ) ^ (n - 53) < r (|v| * adjacent) := by
    have grid : IsBinary64 ((2 : ℝ) ^ n * adjacent) := by
      have : (2 : ℝ) ^ n * adjacent = ((2 ^ 52 + 1 : ℤ) : ℝ) * (2 : ℝ) ^ (n - 105) := by
        rw [split, adjacent]; norm_num; ring
      rw [this]
      exact binary64_of_le (by norm_num) (by omega)
    have := h.mono (mul_le_mul_of_nonneg_right lower (show 0 ≤ adjacent by unfold adjacent; positivity))
    rw [h.exact grid] at this
    refine lt_of_lt_of_le ?_ this
    rw [split]
    exact mul_lt_mul_of_pos_left (by unfold adjacent; norm_num) (by positivity)
  have half : (2 : ℝ) ^ (n - 52) = 2 * (2 : ℝ) ^ (n - 53) := by
    rw [show n - 52 = (n - 53) + 1 by ring, zpow_add₀ (by norm_num), zpow_one, mul_comm]
  have positive : (0 : ℝ) < (2 : ℝ) ^ (n - 53) := by positivity
  by_contra! stuck
  have closer := h.nearest (v + r (|v| * adjacent)) _ next
  rw [abs_of_neg (by linarith : r (v + r (|v| * adjacent)) - (v + r (|v| * adjacent)) < 0)] at closer
  rcases abs_cases (v + (2 : ℝ) ^ (n - 52) - (v + r (|v| * adjacent))) with ⟨e, _⟩ | ⟨e, _⟩ <;>
    rw [e] at closer <;> linarith

/-- `up` for smaller values: zero steps to the least subnormal, and otherwise the
    bit pattern moves to the next significand with the same exponent. -/
theorem up_small_exceeds {m e : ℤ} (hm : |m| < 2 ^ 53) (he : -1074 ≤ e) :
    IsBinary64 (((m + 1 : ℤ) : ℝ) * (2 : ℝ) ^ e) ∧ (m : ℝ) * (2 : ℝ) ^ e < ((m + 1 : ℤ) : ℝ) * (2 : ℝ) ^ e := by
  refine ⟨binary64_of_le (by rw [abs_lt] at hm; rw [abs_le]; omega) he, ?_⟩
  exact mul_lt_mul_of_pos_right (by push_cast; linarith) (by positivity)

/-- `hi` is a valid result of `up v` and `lo` of `down v = -up(-v)`. -/
def IsUp (v hi : ℝ) : Prop := IsBinary64 hi ∧ v < hi
def IsDown (v lo : ℝ) : Prop := IsBinary64 lo ∧ lo < v

theorem IsBinary64.neg {v : ℝ} (hv : IsBinary64 v) : IsBinary64 (-v) := by
  obtain ⟨m, e, hm, he, rfl⟩ := hv
  exact ⟨-m, e, by rwa [abs_neg], he, by push_cast; ring⟩

theorem isUp_step (h : Nearest IsBinary64 r) {v : ℝ} (hv : IsBinary64 v)
    (size : (2 : ℝ) ^ (-960 : ℤ) ≤ |v|) : IsUp v (r (v + r (|v| * adjacent))) :=
  ⟨h.member _, up_exceeds h hv size⟩

theorem isDown_of_isUp_neg {v hi : ℝ} (h : IsUp (-v) hi) : IsDown v (-hi) :=
  ⟨h.1.neg, by linarith [h.2]⟩

/-- One outward step after rounding an exact real operation encloses its result. -/
theorem outward_step_sound (h : Nearest IsBinary64 r) {x lo hi : ℝ}
    (hlo : IsDown (r x) lo) (hhi : IsUp (r x) hi) : lo ≤ x ∧ x ≤ hi :=
  ⟨h.ge_of_gt hlo.1 hlo.2, h.le_of_lt hhi.1 hhi.2⟩

/-- Outward addition of real enclosures. -/
theorem outward_add_sound (h : Nearest IsBinary64 r) {a b aLo aHi bLo bHi lo hi : ℝ}
    (ha : aLo ≤ a ∧ a ≤ aHi) (hb : bLo ≤ b ∧ b ≤ bHi)
    (hlo : IsDown (r (aLo + bLo)) lo) (hhi : IsUp (r (aHi + bHi)) hi) : lo ≤ a + b ∧ a + b ≤ hi :=
  ⟨(h.ge_of_gt hlo.1 hlo.2).trans (add_le_add ha.1 hb.1),
    (add_le_add ha.2 hb.2).trans (h.le_of_lt hhi.1 hhi.2)⟩

/-- `sumOfThree` in `filters.ts`. `firstExact` and `secondExact` are Knuth's
    two-sum identity, assumed for the two error terms. -/
theorem sum_of_three_sound (h : Nearest IsBinary64 r)
    {a b c partialSum total error₁ error₂ tailLo tailHi lo hi : ℝ}
    (firstExact : partialSum + error₁ = a + b) (secondExact : total + error₂ = partialSum + c)
    (hTailLo : IsDown (r (error₁ + error₂)) tailLo) (hTailHi : IsUp (r (error₁ + error₂)) tailHi)
    (hlo : IsDown (r (total + tailLo)) lo) (hhi : IsUp (r (total + tailHi)) hi) :
    lo ≤ a + b + c ∧ a + b + c ≤ hi := by
  have := outward_add_sound h ⟨le_refl total, le_refl total⟩ (outward_step_sound h hTailLo hTailHi) hlo hhi
  rwa [show total + (error₁ + error₂) = a + b + c by linarith] at this

/-- The acceptance test of `closeRepresentative` in `filters.ts` bounds the
    error of the returned midpoint for every value in the enclosure. -/
theorem close_representative_sound (h : Nearest IsBinary64 r) {x lo hi candidate errorLo errorHi size : ℝ}
    (hlo : IsBinary64 lo) (hhi : IsBinary64 hi) (inside : lo ≤ x ∧ x ≤ hi)
    (error : errorLo ≤ candidate - x ∧ candidate - x ≤ errorHi)
    (accepted : max (-errorLo) errorHi ≤ r ((2 : ℝ) ^ (-44 : ℤ) * min size (max 1 (max lo (-hi))))) :
    |candidate - x| ≤ (2 : ℝ) ^ (-44 : ℤ) * max 1 |x| := by
  have reference : max 1 (max lo (-hi)) ≤ max 1 |x| :=
    max_le_max_left _ (max_le (inside.1.trans (le_abs_self x)) ((neg_le_neg inside.2).trans (neg_le_abs x)))
  -- Scaling a binary64 number of size at least one by 2^-44 is exact.
  have scaled {y : ℝ} (hy : IsBinary64 y) (large : 1 ≤ y) : IsBinary64 ((2 : ℝ) ^ (-44 : ℤ) * y) := by
    obtain ⟨n, lower, upper⟩ := exists_mem_Ico_zpow (zero_lt_one.trans_le large) (by norm_num : (1 : ℝ) < 2)
    have hn : 0 ≤ n := by
      have : (2 : ℝ) ^ (0 : ℤ) < (2 : ℝ) ^ (n + 1) := by rw [zpow_zero]; exact large.trans_lt upper
      have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp this
      omega
    have abs : |y| = y := abs_of_pos (zero_lt_one.trans_le large)
    obtain ⟨m, hm, value⟩ := binade_units hy (abs.symm ▸ lower) (abs.symm ▸ upper)
    refine ⟨m, n - 52 - 44, hm, by omega, ?_⟩
    rw [value, sub_eq_add_neg (n - 52), zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    ring
  have grid : IsBinary64 ((2 : ℝ) ^ (-44 : ℤ) * max 1 (max lo (-hi))) := by
    apply scaled _ (le_max_left _ _)
    rcases max_choice 1 (max lo (-hi)) with e | e <;> rw [e]
    · exact ⟨1, 0, by norm_num, by norm_num, by norm_num⟩
    · rcases max_choice lo (-hi) with e | e <;> rw [e]
      exacts [hlo, hhi.neg]
  have rounded := h.mono (mul_le_mul_of_nonneg_left (min_le_right size (max 1 (max lo (-hi))))
    (show (0 : ℝ) ≤ (2 : ℝ) ^ (-44 : ℤ) by positivity))
  rw [h.exact grid] at rounded
  have bound := (accepted.trans rounded).trans
    (mul_le_mul_of_nonneg_left reference (show (0 : ℝ) ≤ (2 : ℝ) ^ (-44 : ℤ) by positivity))
  rw [abs_le]
  exact ⟨by linarith [(le_max_left (-errorLo) errorHi).trans bound, error.1],
    error.2.trans ((le_max_right (-errorLo) errorHi).trans bound)⟩

/-- Relative error of rounding with an unlimited exponent. -/
theorem relative_error (h : Nearest IsBinary53 r) (x : ℝ) : |r x - x| ≤ 1 / 2 ^ 53 * |x| := by
  rcases eq_or_ne x 0 with rfl | nonzero
  · rw [h.exact ⟨0, 0, by norm_num, by norm_num⟩]; simp
  obtain ⟨n, lower, upper⟩ := exists_mem_Ico_zpow (abs_pos.mpr nonzero) (by norm_num : (1 : ℝ) < 2)
  have unit : (0 : ℝ) < (2 : ℝ) ^ (n - 52) := by positivity
  have binade : (2 : ℝ) ^ n = 2 ^ 52 * (2 : ℝ) ^ (n - 52) := by
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; congr 1; push_cast; ring
  have distance : |(round (x / (2 : ℝ) ^ (n - 52)) : ℝ) * (2 : ℝ) ^ (n - 52) - x| ≤ (2 : ℝ) ^ (n - 52) / 2 := by
    have := mul_le_mul_of_nonneg_right (abs_sub_round (x / (2 : ℝ) ^ (n - 52))) unit.le
    rw [← abs_of_pos unit, ← abs_mul, abs_of_pos unit, sub_mul, div_mul_cancel₀ _ unit.ne', abs_sub_comm] at this
    linarith
  have bounded : |round (x / (2 : ℝ) ^ (n - 52))| ≤ 2 ^ 53 := by
    have quotient : |x / (2 : ℝ) ^ (n - 52)| < 2 ^ 53 := by
      rw [abs_div, abs_of_pos unit, div_lt_iff₀ unit]
      rw [zpow_add₀ (by norm_num), zpow_one, binade] at upper
      linarith
    have near := abs_sub_round (x / (2 : ℝ) ^ (n - 52))
    have : |((round (x / (2 : ℝ) ^ (n - 52)) : ℤ) : ℝ)| < 2 ^ 53 + 1 := by
      have := abs_sub_abs_le_abs_sub ((round (x / (2 : ℝ) ^ (n - 52)) : ℤ) : ℝ) (x / (2 : ℝ) ^ (n - 52))
      rw [abs_sub_comm] at this
      linarith
    exact Int.lt_add_one_iff.mp (by exact_mod_cast this)
  refine ((h.nearest x _ (binary53_of_le bounded)).trans distance).trans ?_
  rw [binade] at lower
  linarith

/-- Unit roundoff. -/
private theorem rounded_bounds (h : Nearest IsBinary53 r) (x : ℝ) :
    -(1 / 2 ^ 53 * |x|) ≤ r x - x ∧ r x - x ≤ 1 / 2 ^ 53 * |x| := abs_le.mp (relative_error h x)

private theorem rounded_ge (h : Nearest IsBinary53 r) {x y : ℝ} (hx : 0 ≤ y) (hy : y ≤ x) :
    (1 - 1 / 2 ^ 53) * y ≤ r x := by
  have := (rounded_bounds h x).1
  rw [abs_of_nonneg (hx.trans hy)] at this
  linarith

/-- `div` in `complex.ts` represents `br² + bi²` by `high + low`. The tail
    `split` is the exact error of the fast two-sum that forms `high`. -/
theorem denominator_error (h : Nearest IsBinary53 r) {br bi split : ℝ}
    (splitExact : r (r (br ^ 2) + r (bi ^ 2)) + split = r (br ^ 2) + r (bi ^ 2)) :
    let high := r (r (br ^ 2) + r (bi ^ 2))
    let low := r (split + r ((br ^ 2 - r (br ^ 2)) + (bi ^ 2 - r (bi ^ 2))))
    |br ^ 2 + bi ^ 2 - high| ≤ 3 / 2 ^ 53 * high ∧
      |low - (br ^ 2 + bi ^ 2 - high)| ≤ 4 / 2 ^ 106 * high ∧ 0 ≤ high := by
  intro high low
  obtain ⟨p₁, p₂⟩ := rounded_bounds h (br ^ 2)
  obtain ⟨q₁, q₂⟩ := rounded_bounds h (bi ^ 2)
  rw [abs_of_nonneg (sq_nonneg br)] at p₁ p₂
  rw [abs_of_nonneg (sq_nonneg bi)] at q₁ q₂
  have bp := sq_nonneg br
  have bq := sq_nonneg bi
  have sumNonneg : 0 ≤ r (br ^ 2) + r (bi ^ 2) := by linarith
  obtain ⟨s₁, s₂⟩ := rounded_bounds h (r (br ^ 2) + r (bi ^ 2))
  rw [abs_of_nonneg sumNonneg] at s₁ s₂
  change -_ ≤ high - _ at s₁
  change high - _ ≤ _ at s₂
  change high + split = _ at splitExact
  set g := (br ^ 2 - r (br ^ 2)) + (bi ^ 2 - r (bi ^ 2)) with hg
  have gBound : |g| ≤ 1 / 2 ^ 53 * (br ^ 2 + bi ^ 2) := abs_le.mpr ⟨by linarith, by linarith⟩
  have splitBound : |split| ≤ 1 / 2 ^ 53 * (r (br ^ 2) + r (bi ^ 2)) := abs_le.mpr ⟨by linarith, by linarith⟩
  have inner := relative_error h g
  have outer := relative_error h (split + r g)
  have total := abs_add_le split (r g)
  have near := abs_sub_abs_le_abs_sub (r g) g
  have highNonneg : 0 ≤ high := by linarith
  have combined : |low - (split + g)| ≤ 1 / 2 ^ 53 * |split + r g| + 1 / 2 ^ 53 * |g| := by
    calc |low - (split + g)| = |(low - (split + r g)) + (r g - g)| := by congr 1; ring
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add outer inner)
  refine ⟨abs_le.mpr ⟨by linarith, by linarith⟩, ?_, highNonneg⟩
  rw [show br ^ 2 + bi ^ 2 - high = split + g by rw [hg]; linarith]
  linarith

/-- `quickRatio` in `complex.ts`, with an unlimited exponent range. Three
    error-free transformations are assumed: `products` is Dekker's exact product,
    `twoSum` is Knuth's identity, and `remainder` is the exact remainder of the
    rounded quotient, which the runtime computes without rounding error. If
    both ends of the error interval round to one value, that value is the
    correctly rounded quotient. -/
theorem quick_ratio_correct (h : Nearest IsBinary53 r)
    {numerator denominator p q sum pError qError sumError high low : ℝ}
    (products : p + pError + (q + qError) = numerator) (twoSum : sum + sumError = p + q)
    (highPos : 0 < high)
    (denominatorNear : |denominator - high| ≤ 3 / 2 ^ 53 * high)
    (lowNear : |low - (denominator - high)| ≤ 4 / 2 ^ 106 * high) :
    let estimate := r (sum / high)
    let tail := r (sumError + r (pError + qError))
    let remainder := sum - estimate * high
    let correction := r (r (remainder + r (tail - r (estimate * low))) / high)
    let error := r (r (1 / 2 ^ 98 * |estimate|) +
      r (r (1 / 2 ^ 49 * r (r (|sumError| + |pError|) + |qError|)) / high))
    r (estimate + r (correction - error)) = r (estimate + r (correction + error)) →
      r (estimate + r (correction - error)) = r (numerator / denominator) := by
  intro estimate tail remainder correction error agree
  -- Scale every quantity by `high`. `A` measures the estimate and `T` the tails.
  set A := |estimate| * high with hA
  set T := |sumError| + |pError| + |qError| with hT
  have A0 : 0 ≤ A := by positivity
  have T0 : 0 ≤ T := by positivity
  have se := abs_nonneg sumError
  have pe := abs_nonneg pError
  have qe := abs_nonneg qError
  have denominatorPos : 0 < denominator := by
    have := (abs_le.mp denominatorNear).1
    linarith
  have remainderBound : |remainder| ≤ 2 / 2 ^ 53 * A := by
    have e := relative_error h (sum / high)
    have scaled := mul_le_mul_of_nonneg_right e highPos.le
    rw [← abs_of_pos highPos, ← abs_mul, abs_of_pos highPos, sub_mul, div_mul_cancel₀ _ highPos.ne',
      abs_sub_comm, mul_assoc, abs_div, abs_of_pos highPos, div_mul_cancel₀ _ highPos.ne'] at scaled
    change |remainder| ≤ _ at scaled
    have : |sum| ≤ |remainder| + A := by
      calc |sum| = |remainder + estimate * high| := by congr 1; ring
        _ ≤ |remainder| + |estimate * high| := abs_add_le _ _
        _ = _ := by rw [abs_mul, abs_of_pos highPos]
    linarith
  set exactTail := sumError + (pError + qError) with hExactTail
  have tailBound : |exactTail| ≤ T := by
    have := abs_add_le sumError (pError + qError)
    have := abs_add_le pError qError
    linarith
  have tailError : |tail - exactTail| ≤ 5 / 2 / 2 ^ 53 * T := by
    have inner := relative_error h (pError + qError)
    have outer := relative_error h (sumError + r (pError + qError))
    have := abs_add_le pError qError
    have := abs_add_le sumError (r (pError + qError))
    have := abs_sub_abs_le_abs_sub (r (pError + qError)) (pError + qError)
    calc |tail - exactTail| = |(tail - (sumError + r (pError + qError))) + (r (pError + qError) - (pError + qError))| := by
          congr 1; rw [hExactTail]; ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ _ := by linarith
  set exactLow := denominator - high with hExactLow
  have lowProduct : |estimate * exactLow| ≤ 3 / 2 ^ 53 * A := by
    rw [abs_mul, hA]
    calc _ ≤ |estimate| * (3 / 2 ^ 53 * high) := mul_le_mul_of_nonneg_left denominatorNear (abs_nonneg _)
      _ = _ := by ring
  have lowError : |estimate * low - estimate * exactLow| ≤ 4 / 2 ^ 106 * A := by
    rw [← mul_sub, abs_mul, hA]
    calc _ ≤ |estimate| * (4 / 2 ^ 106 * high) := mul_le_mul_of_nonneg_left lowNear (abs_nonneg _)
      _ = _ := by ring
  have productError : |r (estimate * low) - estimate * exactLow| ≤ 8 / 2 ^ 106 * A := by
    have e := relative_error h (estimate * low)
    have := abs_sub_abs_le_abs_sub (estimate * low) (estimate * exactLow)
    have := abs_sub_le (r (estimate * low)) (estimate * low) (estimate * exactLow)
    linarith
  set w := r (tail - r (estimate * low)) with hw
  have wError : |w - (exactTail - estimate * exactLow)| ≤ 4 / 2 ^ 53 * T + 12 / 2 ^ 106 * A := by
    have e := relative_error h (tail - r (estimate * low))
    have difference : |(tail - r (estimate * low)) - (exactTail - estimate * exactLow)| ≤
        5 / 2 / 2 ^ 53 * T + 8 / 2 ^ 106 * A := by
      calc _ = |(tail - exactTail) - (r (estimate * low) - estimate * exactLow)| := by congr 1; ring
        _ ≤ _ := (abs_sub _ _).trans (add_le_add tailError productError)
    have size : |exactTail - estimate * exactLow| ≤ T + 3 / 2 ^ 53 * A :=
      (abs_sub _ _).trans (add_le_add tailBound lowProduct)
    have := abs_sub_abs_le_abs_sub (tail - r (estimate * low)) (exactTail - estimate * exactLow)
    have := abs_sub_le w (tail - r (estimate * low)) (exactTail - estimate * exactLow)
    linarith
  set X := remainder + (exactTail - estimate * exactLow) with hX
  have XBound : |X| ≤ T + 5 / 2 ^ 53 * A := by
    have := abs_add_le remainder (exactTail - estimate * exactLow)
    have := (abs_sub exactTail (estimate * exactLow)).trans (add_le_add tailBound lowProduct)
    linarith
  set v := r (remainder + w) with hv
  have vError : |v - X| ≤ 21 / 4 / 2 ^ 53 * T + 18 / 2 ^ 106 * A := by
    have e := relative_error h (remainder + w)
    have shift : (remainder + w) - X = w - (exactTail - estimate * exactLow) := by rw [hX]; ring
    have := abs_sub_abs_le_abs_sub (remainder + w) X
    have := abs_sub_le v (remainder + w) X
    rw [shift] at *
    linarith
  -- The exact correction to the estimate, multiplied by `high`.
  set exact := (numerator / denominator - estimate) * high with hExact
  have exactValue : exact = X - X * exactLow / denominator := by
    have : numerator = sum + exactTail := by rw [hExactTail]; linarith
    rw [hExact, this, hX, hExactLow]
    field_simp
    ring
  have exactNear : |exact - X| ≤ 7 / 2 / 2 ^ 53 * T + 18 / 2 ^ 106 * A := by
    have ratio : |exactLow / denominator| ≤ 7 / 2 / 2 ^ 53 := by
      rw [abs_div, abs_of_pos denominatorPos, div_le_iff₀ denominatorPos]
      have := (abs_le.mp denominatorNear).1
      linarith
    rw [exactValue, sub_sub_cancel_left, abs_neg, mul_div_assoc, abs_mul]
    have := mul_le_mul XBound ratio (abs_nonneg _) (by positivity)
    linarith
  have correctionError : |correction * high - v| ≤ 1 / 2 ^ 53 * |v| := by
    have scaled := mul_le_mul_of_nonneg_right (relative_error h (v / high)) highPos.le
    rwa [← abs_of_pos highPos, ← abs_mul, abs_of_pos highPos, sub_mul, div_mul_cancel₀ _ highPos.ne',
      mul_assoc, abs_div, abs_of_pos highPos, div_mul_cancel₀ _ highPos.ne'] at scaled
  have vBound : |v| ≤ 9 / 8 * T + 6 / 2 ^ 53 * A := by
    have := abs_sub_abs_le_abs_sub v X
    linarith
  have total : |exact - correction * high| ≤ 10 / 2 ^ 53 * T + 43 / 2 ^ 106 * A := by
    have a := abs_sub_le exact X (correction * high)
    have b := abs_sub_le X v (correction * high)
    rw [abs_sub_comm X v, abs_sub_comm v (correction * high)] at b
    linarith
  have correctionBound : |correction * high| ≤ 5 / 4 * T + 7 / 2 ^ 53 * A := by
    have := abs_sub_abs_le_abs_sub (correction * high) v
    linarith
  -- The computed error bound keeps most of its nominal size.
  have errorLarge : 15 / 2 ^ 53 * T + 200 / 2 ^ 106 * A ≤ error * high := by
    have e₁ := rounded_ge h (by positivity) (le_refl (1 / 2 ^ 98 * |estimate|))
    have t₁ := rounded_ge h (by positivity) (le_refl (|sumError| + |pError|))
    have t₂ := rounded_ge h (y := (1 - 1 / 2 ^ 53) * T) (x := r (|sumError| + |pError|) + |qError|)
      (mul_nonneg (by norm_num) T0) (by linarith)
    have t₃ := rounded_ge h (y := 1 / 2 ^ 49 * ((1 - 1 / 2 ^ 53) * ((1 - 1 / 2 ^ 53) * T)))
      (x := 1 / 2 ^ 49 * r (r (|sumError| + |pError|) + |qError|))
      (mul_nonneg (by norm_num) (mul_nonneg (by norm_num) (mul_nonneg (by norm_num) T0)))
      (mul_le_mul_of_nonneg_left t₂ (by norm_num))
    set c : ℝ := (1 - 1 / 2 ^ 53) with hc
    have c0 : 0 ≤ c := by rw [hc]; norm_num
    have t₄ := rounded_ge h (y := c * (1 / 2 ^ 49 * (c * (c * T))) / high)
      (x := r (1 / 2 ^ 49 * r (r (|sumError| + |pError|) + |qError|)) / high)
      (by positivity) (div_le_div_of_nonneg_right t₃ highPos.le)
    have last := rounded_ge h (y := c * (1 / 2 ^ 98 * |estimate|) +
        c * (c * (1 / 2 ^ 49 * (c * (c * T))) / high)) (by positivity) (add_le_add e₁ t₄)
    have scaled := mul_le_mul_of_nonneg_right last highPos.le
    refine le_trans ?_ scaled
    rw [show c * (c * (1 / 2 ^ 98 * |estimate|) + c * (c * (1 / 2 ^ 49 * (c * (c * T))) / high)) * high =
      c ^ 2 / 2 ^ 98 * A + c ^ 5 / 2 ^ 49 * T by rw [hA]; field_simp]
    have k₁ : 200 / 2 ^ 106 ≤ c ^ 2 / 2 ^ 98 := by rw [hc]; norm_num
    have k₂ : 15 / 2 ^ 53 ≤ c ^ 5 / 2 ^ 49 := by rw [hc]; norm_num
    linarith [mul_le_mul_of_nonneg_right k₁ A0, mul_le_mul_of_nonneg_right k₂ T0]
  have errorNonneg : 0 ≤ error * high := le_trans (by positivity) errorLarge
  have scale {x y : ℝ} (hxy : x * high ≤ y * high) : x ≤ y := le_of_mul_le_mul_right hxy highPos
  have stepError (x : ℝ) : |r x * high - x * high| ≤ 1 / 2 ^ 53 * |x * high| := by
    have := mul_le_mul_of_nonneg_right (relative_error h x) highPos.le
    rwa [← abs_of_pos highPos, ← abs_mul, abs_of_pos highPos, sub_mul, mul_assoc,
      show |x| * high = |x * high| by rw [abs_mul, abs_of_pos highPos]] at this
  have totalPair := abs_le.mp total
  have ratioScaled : numerator / denominator * high = estimate * high + exact := by rw [hExact]; ring
  have lower : estimate + r (correction - error) ≤ numerator / denominator := by
    apply scale
    have near := (abs_le.mp (stepError (correction - error))).2
    have := abs_sub (correction * high) (error * high)
    rw [abs_of_nonneg errorNonneg] at this
    rw [sub_mul] at near
    rw [ratioScaled, add_mul]
    linarith
  have upper : numerator / denominator ≤ estimate + r (correction + error) := by
    apply scale
    have near := (abs_le.mp (stepError (correction + error))).1
    have := abs_add_le (correction * high) (error * high)
    rw [abs_of_nonneg errorNonneg] at this
    rw [add_mul] at near
    rw [ratioScaled, add_mul]
    linarith
  exact le_antisymm (h.mono lower) ((h.mono upper).trans_eq agree.symm)

/-- Equal and opposite exact products give the zero that `quickRatio` returns. -/
theorem quick_ratio_zero {numerator denominator p q pError qError : ℝ}
    (products : p + pError + (q + qError) = numerator) (sum : p + q = 0) (tails : pError = -qError) :
    numerator / denominator = 0 := by
  rw [← products, tails, show p + -qError + (q + qError) = p + q by ring, sum, zero_div]

end Electroacoustics.Rounding
