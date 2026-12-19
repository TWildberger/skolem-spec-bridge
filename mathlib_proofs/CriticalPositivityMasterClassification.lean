import Order6NotTameClass
import Order6CriticalThresholdPi
import Order6ExactThresholdEquivalence
import Order6InhomogeneousThresholdEquivalence
import Order8MultiFrequencyPositivity
import LiCayleyGrhPositivityBridge
import Mathlib.Algebra.LinearRecurrence
import Mathlib.Analysis.SpecificLimits.Normed

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Master Classification & Exact-Reduction Capstone for Critical and Multi-Frequency LRS
  `UltimatePositivity` (`CriticalPositivityMasterClassification.lean`)

Formalized in Lean `v4.36.0` against stock `Mathlib` (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`)
with zero `sorry`, zero `native_decide`, zero warnings, and standard foundational axioms
`{propext, Classical.choice, Quot.sound}`.

This module unites the six-module `alpoge-skolem-spec-audit` formalization suite into an honest,
modular classification and exact-reduction capstone (explicitly avoiding any false claim of an
exhaustive effective decision procedure across all Order-`6+` recurrences):

1. **Arm 1 — Strict Normalized Dominant Margin Soundness vs. Nonnegative-Margin Integer LRS
   Counterexample (`strictNormalizedMargin_implies_ultimatePositivity`,
   `strictNormalizedMargin_rawRemainder_implies_ultimatePositivity`,
   `nonnegDominantPart_not_sufficient_counterexample`):**
   - A strict uniform positive margin `δ ≤ dom n` (`δ > 0`) on the top normalized shell
     `u n = R^n * n^κ * (dom n + rem n)` (`rem n → 0`) implies `∀ᶠ n in atTop, 0 < u n`
     (and hence `UltimatePositivity`).
   - Sharpness witness (`u_n = 2^n + (-2)^n - 1`, `a = [-4, 4, 1]`, `init = [1, -1, 7]`):
     satisfies `IsRecList`, has nonnegative dominant part `2^n + (-2)^n ≥ 0` for **every** `n : ℕ`
     (so `IsStableClass` holds on the radius-`2` dominant shell while the `-1` root is strictly
     subdominant of modulus `1 < 2`), yet `u_{2k+1} = -1 < 0` for all `k : ℕ`, refuting
     `UltimatePositivity`.

2. **Arm 2 — Orbit-Closure Recurrent Negative Lead Without Rational-Independence Assumption
   (`unitCircle_simultaneous_return_times`,
   `singleNegativeLead_implies_frequently_neg_and_not_ultimatePositivity`,
   `ambientTorus_spurious_negative_counterexample`):**
   - For **any** `s : ℕ` and unit-circle tuple `z : Fin s → ℂ` (`∀ i, ‖z i‖ = 1`, with zero
     rational-independence or non-torsion hypotheses), simultaneous return times `h ≥ N` (`1 ≤ h`)
     exist with `‖(z i)^h - 1‖ < ε` for all `i`.
   - Consequently, a single negative value `F m₀ < 0` of the top-degree trigonometric lead
     `F n = ∑ i, Re(c_i * z_i^n)` along the actual orbit `ℕ` forces `∃ᶠ n in atTop, F n ≤ -η`
     (`η > 0`), hence `∃ᶠ n in atTop, u n < 0` and `¬ UltimatePositivity` under any `o(1)`
     normalized remainder.
   - Conversely, on dependent frequencies `(z, z^2)`, `G(w_1, w_2) = Re(w_1^2 - w_2) + 1/2` takes
     `-3/2 < 0` at `(i, 1) ∈ (S^1)^2` on the ambient torus while remaining identically `1/2 > 0`
     along the actual orbit `(z^n, (z^2)^n)`, proving negativity must be witnessed on the orbit
     closure rather than the ambient torus.

3. **Arm 3 — Geometric Subdominant-Tail Rescaling for `|B| > π * A`
   (`geometric_subdominant_tail_rescaled_tendsto_zero`,
   `not_eventually_nonneg_of_gt_pi_mul_with_geometric_tail`):**
   - Bridges unnormalized sequences
     `u n = R^n * ((A * n + C) * (1 - cos(2π(nα - β))) + B * sin(2π(nα - β))) + E_raw n`
     with geometric subdominant remainder `|E_raw n| ≤ M * r^n` (`0 ≤ r < R`, `R > 0`) to
     `Order6CriticalThresholdPi.not_eventually_nonneg_of_gt_pi_mul_with_subdominant_tail` by
     proving `(n : ℝ) * (E_raw n / R^n) → 0`, yielding `¬ UltimatePositivity` whenever `|B| > π * A`
     and `Irrational α`.

4. **Arm 4 — Two-Sided Subdominant-Tail Band Sandwich & Exact Tail-Free Specialization
   (`critical_tail_band_sandwich`, `critical_tail_band_iff_of_finite_ambiguity`,
   `critical_zero_tail_specialization`):**
   - Sandwiches `UltimatePositivity` of `u n = R^n * H n + E_raw n` (`|E_raw n| ≤ R^n * η n`,
     `η n ≥ 0`) between `InnerDefiniteNegSet H η = {n | H n < -η n}` and
     `OuterPotentialNegSet H η = {n | H n < η n}`, proves exact two-way equivalence whenever
     `AmbiguityBandSet H η = {n | |H n| ≤ η n}` is finite, and specializes at `E_raw = 0, η = 0`
     directly to `Order6InhomogeneousThreshold.inhomCritSeq_ultimatePositivity_iff_exceedance_finite`.

5. **Arm 5 — Stock-Mathlib `LinearRecurrence ℤ` Bridge & Unified Capstone
   (`toMathlibLinearRecurrence`, `listRecurrence_isSolution_linearRecurrence`,
   `listRecurrence_eq_mkSol`, `criticalPositivityMasterClassification`):**
   - Certifies every `listRecurrence a init` (`init.length = a.length`)—including `Variant B`,
     `Variant C`, the Order-8 hypotenuse-`65` witness, and the `2^n + (-2)^n - 1` `IsStableClass`
     counterexample—as a genuine stock-Mathlib `LinearRecurrence.IsSolution`, and packages all
     seven classification, reduction, multi-frequency, and Li–Cayley Dirichlet GRH bridges into
     `criticalPositivityMasterClassification`.
-/

namespace CriticalPositivityMaster

noncomputable section

open Real Complex Filter Polynomial Set
open scoped Topology BigOperators

/-! ## 1. Arm 1 — Strict Normalized Dominant Margin Soundness vs. `2^n + (-2)^n - 1` Counterexample -/

/-- **Arm 1a (Strict Normalized Dominant Margin Soundness):**
If `u n = R^n * n^κ * (dom n + rem n)` eventually (`R > 0`), the normalized dominant shell has a
strict uniform positive lower margin `δ ≤ dom n` (`δ > 0`), and `rem n → 0`, then `u n > 0`
eventually (and in particular `UltimatePositivity` `∀ᶠ n in atTop, 0 ≤ u n` holds). -/
theorem strictNormalizedMargin_implies_ultimatePositivity
    {u dom rem : ℕ → ℝ} {R δ : ℝ} {κ : ℕ}
    (hR : 0 < R) (hδ : 0 < δ)
    (hDecomp : ∀ᶠ n : ℕ in Filter.atTop, u n = R ^ n * (n : ℝ) ^ κ * (dom n + rem n))
    (hMargin : ∀ᶠ n : ℕ in Filter.atTop, δ ≤ dom n)
    (hRem : Filter.Tendsto rem Filter.atTop (𝓝 0)) :
    (∀ᶠ n : ℕ in Filter.atTop, 0 < u n) ∧ (∀ᶠ n : ℕ in Filter.atTop, 0 ≤ u n) := by
  have hRemSmall : ∀ᶠ n : ℕ in Filter.atTop, |rem n| < δ / 2 := by
    have hball : Metric.ball (0 : ℝ) (δ / 2) ∈ 𝓝 (0 : ℝ) :=
      Metric.ball_mem_nhds 0 (half_pos hδ)
    filter_upwards [hRem hball] with n hn
    simpa [Real.dist_eq] using hn
  have hStrict : ∀ᶠ n : ℕ in Filter.atTop, 0 < u n := by
    filter_upwards [hDecomp, hMargin, hRemSmall, Filter.eventually_ge_atTop 1] with
      n hEq hDom hRemLt hn1
    have hRn : 0 < R ^ n := pow_pos hR n
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hnκ : 0 < (n : ℝ) ^ κ := pow_pos hn_pos κ
    have hRemLo : -(δ / 2) < rem n := (abs_lt.mp hRemLt).1
    have hSumPos : 0 < dom n + rem n := by linarith
    rw [hEq]
    exact mul_pos (mul_pos hRn hnκ) hSumPos
  exact ⟨hStrict, hStrict.mono fun _ h => h.le⟩

/-- **Arm 1b (Unnormalized Raw-Remainder Corollary):**
If `u n = R^n * n^κ * dom n + E_raw n` eventually (`R > 0`), `δ ≤ dom n` (`δ > 0`), and
`|E_raw n| / (R^n * n^κ) → 0`, then `u n > 0` eventually (and `∀ᶠ n in atTop, 0 ≤ u n`). -/
theorem strictNormalizedMargin_rawRemainder_implies_ultimatePositivity
    {u dom E_raw : ℕ → ℝ} {R δ : ℝ} {κ : ℕ}
    (hR : 0 < R) (hδ : 0 < δ)
    (hDecomp : ∀ᶠ n : ℕ in Filter.atTop, u n = R ^ n * (n : ℝ) ^ κ * dom n + E_raw n)
    (hMargin : ∀ᶠ n : ℕ in Filter.atTop, δ ≤ dom n)
    (hRaw : Filter.Tendsto (fun n : ℕ => |E_raw n| / (R ^ n * (n : ℝ) ^ κ))
      Filter.atTop (𝓝 0)) :
    (∀ᶠ n : ℕ in Filter.atTop, 0 < u n) ∧ (∀ᶠ n : ℕ in Filter.atTop, 0 ≤ u n) := by
  let rem : ℕ → ℝ := fun n => E_raw n / (R ^ n * (n : ℝ) ^ κ)
  have hDecompNorm :
      ∀ᶠ n : ℕ in Filter.atTop, u n = R ^ n * (n : ℝ) ^ κ * (dom n + rem n) := by
    filter_upwards [hDecomp, Filter.eventually_ge_atTop 1] with n hEq hn1
    have hRn : 0 < R ^ n := pow_pos hR n
    have hnκ : 0 < (n : ℝ) ^ κ := pow_pos (Nat.cast_pos.mpr (by omega)) κ
    have hScaleNe : R ^ n * (n : ℝ) ^ κ ≠ 0 := (mul_pos hRn hnκ).ne'
    dsimp [rem]
    rw [hEq, mul_add, mul_div_cancel₀ _ hScaleNe]
  have hRemTend : Filter.Tendsto rem Filter.atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hRaw
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn1
    have hScalePos : 0 < R ^ n * (n : ℝ) ^ κ :=
      mul_pos (pow_pos hR n) (pow_pos (Nat.cast_pos.mpr (by omega)) κ)
    dsimp [rem]
    rw [abs_div, abs_of_pos hScalePos]
  exact strictNormalizedMargin_implies_ultimatePositivity hR hδ hDecompNorm hMargin hRemTend

/-- Coefficients `[-4, 4, 1]` of the Order-3 integer recurrence with characteristic polynomial
`(X - 2)(X + 2)(X - 1) = X^3 - X^2 - 4X + 4` (`u_{n+3} = -4 u_n + 4 u_{n+1} + u_{n+2}`). -/
def aStableCounter : List ℤ := [-4, 4, 1]

/-- Initial vector `[1, -1, 7]` realizing `u_n = 2^n + (-2)^n - 1`. -/
def initStableCounter : List ℤ := [1, -1, 7]

/-- Closed form `u_n = 2^n + (-2)^n - 1`. -/
def uStableClosed (n : ℕ) : ℤ := (2 : ℤ) ^ n + (-2 : ℤ) ^ n - 1

private lemma uStableClosed_step3 (n : ℕ) :
    uStableClosed (n + 3) =
      -4 * uStableClosed n + 4 * uStableClosed (n + 1) + 1 * uStableClosed (n + 2) := by
  unfold uStableClosed
  simp only [pow_succ]
  ring

private def stateWinStable (n : ℕ) : List ℤ :=
  [uStableClosed n, uStableClosed (n + 1), uStableClosed (n + 2)]

private lemma recurrenceStep_stateWinStable (n : ℕ) :
    Order6PositivityBoundary.recurrenceStep aStableCounter (stateWinStable n) =
      stateWinStable (n + 1) := by
  simp only [Order6PositivityBoundary.recurrenceStep, aStableCounter, stateWinStable,
    List.tail_cons, List.zipWith_cons_cons, List.zipWith_nil_right,
    List.sum_cons, List.sum_nil, List.cons_append, List.nil_append]
  have h3 := uStableClosed_step3 n
  have h1 : n + 1 + 1 = n + 2 := by omega
  have h2 : n + 1 + 2 = n + 3 := by omega
  rw [h1, h2]
  congr 1; congr 1; congr 1
  linarith

private lemma iterate_stateWinStable (n : ℕ) :
    (Order6PositivityBoundary.recurrenceStep aStableCounter)^[n] initStableCounter =
      stateWinStable n := by
  have h0 : initStableCounter = stateWinStable 0 := by decide
  rw [h0]
  have hGen : ∀ k m : ℕ,
      (Order6PositivityBoundary.recurrenceStep aStableCounter)^[k] (stateWinStable m) =
        stateWinStable (m + k) := by
    intro k
    induction k with
    | zero => intro m; simp
    | succ k ih =>
        intro m
        rw [Function.iterate_succ_apply, recurrenceStep_stateWinStable, ih (m + 1)]
        congr 1; omega
  simpa using hGen n 0

theorem listRecurrence_aStableCounter_eq (n : ℕ) :
    Order6PositivityBoundary.listRecurrence aStableCounter initStableCounter n =
      (2 : ℤ) ^ n + (-2 : ℤ) ^ n - 1 := by
  unfold Order6PositivityBoundary.listRecurrence
  rw [iterate_stateWinStable]
  rfl

theorem isRecList_aStableCounter :
    Order6PositivityBoundary.IsRecList aStableCounter initStableCounter := by
  unfold Order6PositivityBoundary.IsRecList Order6PositivityBoundary.recurrenceCharPoly
  refine ⟨by decide, ?_⟩
  have hlen : aStableCounter.length = 3 := by decide
  change (Polynomial.X ^ 3 - ∑ i : Fin 3,
    Polynomial.C ((aStableCounter[i.val]'(by rw [hlen]; exact i.isLt) : ℤ) : ℚ) *
      Polynomial.X ^ (i : ℕ)).coeff 0 ≠ 0
  rw [Fin.sum_univ_three]
  simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow, Fin.val_zero, Fin.val_one, Fin.val_two]
  norm_num [aStableCounter]

private lemma two_pow_add_neg_two_pow_nonneg :
    ∀ n : ℕ, (0 : ℝ) ≤ (2 : ℝ) ^ n + (-2 : ℝ) ^ n
  | 0 => by norm_num
  | 1 => by norm_num
  | n + 2 => by
      have ih := two_pow_add_neg_two_pow_nonneg n
      have h : (2 : ℝ) ^ (n + 2) + (-2 : ℝ) ^ (n + 2) = 4 * ((2 : ℝ) ^ n + (-2 : ℝ) ^ n) := by
        simp only [pow_succ]
        ring
      rw [h]
      linarith

private lemma neg_two_pow_odd :
    ∀ k : ℕ, (-2 : ℤ) ^ (2 * k + 1) = - ((2 : ℤ) ^ (2 * k + 1))
  | 0 => by decide
  | k + 1 => by
      have ih := neg_two_pow_odd k
      have h : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
      rw [h, pow_succ, pow_succ, ih]
      ring

/-- Exponential-polynomial roots `![2, -2, 1]` of `u_n = 2^n + (-2)^n - 1` at period `L = 1`. -/
def betaStableCounter (i : Fin 3) : ℂ :=
  if i = 0 then 2 else if i = 1 then -2 else 1

/-- Constant polynomial weights `![1, 1, -1]` of `u_n = 2^n + (-2)^n - 1` at period `L = 1`. -/
def polyStableCounter (i : Fin 3) : ℂ[X] :=
  if i = 0 then 1 else if i = 1 then 1 else -1

/-- **Arm 1c (`nonnegDominantPart_not_sufficient_counterexample`):**
Nonnegativity (`0 ≤ dominantPart`) of the dominant spectral shell—i.e., `IsStableClass` without a
strict positive margin `δ > 0`—does **not** imply `UltimatePositivity` once subdominant roots are
present: `u_n = 2^n + (-2)^n - 1` satisfies `IsRecList`, `IsClassForm` at `(L = 1, r = 0)`,
`dominantModulus = 2`, subdominant modulus `‖1‖ = 1 < 2`, and `IsStableClass`
(`dominantPart = 2^n + (-2)^n ≥ 0` for all `n`), yet `u_{2k+1} = -1 < 0` for every `k : ℕ`. -/
theorem nonnegDominantPart_not_sufficient_counterexample :
    Order6PositivityBoundary.IsRecList aStableCounter initStableCounter ∧
    (∀ n : ℕ,
      Order6PositivityBoundary.listRecurrence aStableCounter initStableCounter n =
        (2 : ℤ) ^ n + (-2 : ℤ) ^ n - 1) ∧
    Order6PositivityBoundary.IsClassForm
      (Order6PositivityBoundary.listRecurrence aStableCounter initStableCounter) 1 0
      betaStableCounter polyStableCounter ∧
    Order6PositivityBoundary.dominantModulus betaStableCounter = 2 ∧
    ‖betaStableCounter 2‖ < Order6PositivityBoundary.dominantModulus betaStableCounter ∧
    (∀ (x : ℝ) (n : ℕ),
      Order6PositivityBoundary.dominantPart betaStableCounter polyStableCounter x n =
        (2 : ℝ) ^ n + (-2 : ℝ) ^ n ∧
      0 ≤ Order6PositivityBoundary.dominantPart betaStableCounter polyStableCounter x n) ∧
    Order6PositivityBoundary.IsStableClass betaStableCounter polyStableCounter ∧
    (∀ k : ℕ,
      Order6PositivityBoundary.listRecurrence aStableCounter initStableCounter (2 * k + 1) = -1) ∧
    ¬ (∀ᶠ n : ℕ in Filter.atTop,
        0 ≤ Order6PositivityBoundary.listRecurrence aStableCounter initStableCounter n) := by
  have h10 : (1 : Fin 3) ≠ 0 := by decide
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  have hNorm0 : ‖betaStableCounter 0‖ = 2 := by simp [betaStableCounter]
  have hNorm1 : ‖betaStableCounter 1‖ = 2 := by simp [betaStableCounter, h10]
  have hNorm2 : ‖betaStableCounter 2‖ = 1 := by simp [betaStableCounter, h20, h21]
  have hClass : Order6PositivityBoundary.IsClassForm
      (Order6PositivityBoundary.listRecurrence aStableCounter initStableCounter) 1 0
      betaStableCounter polyStableCounter := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i j hij
      have hre := congrArg Complex.re hij
      fin_cases i <;> fin_cases j <;>
        simp [betaStableCounter] at hre ⊢ <;> norm_num at hre
    · intro i
      fin_cases i <;> simp [betaStableCounter]
    · intro i
      fin_cases i <;> simp [polyStableCounter]
    · intro m
      rw [one_mul, Nat.add_zero, listRecurrence_aStableCounter_eq]
      unfold Order6PositivityBoundary.expPolySum
      rw [Fin.sum_univ_three]
      simp [betaStableCounter, polyStableCounter, h10, h20, h21]
      ring
  have hDomMod : Order6PositivityBoundary.dominantModulus betaStableCounter = 2 := by
    unfold Order6PositivityBoundary.dominantModulus
    have hSup : (Finset.univ.sup fun i : Fin 3 => ‖betaStableCounter i‖₊) =
        ‖betaStableCounter 0‖₊ := by
      apply le_antisymm
      · apply Finset.sup_le
        intro i _
        rw [← NNReal.coe_le_coe, coe_nnNorm, coe_nnNorm, hNorm0]
        fin_cases i <;> simp [betaStableCounter]
      · exact Finset.le_sup (f := fun i : Fin 3 => ‖betaStableCounter i‖₊)
          (Finset.mem_univ (0 : Fin 3))
    rw [hSup, coe_nnNorm, hNorm0]
  have hDomIdx : Order6PositivityBoundary.dominantIndices betaStableCounter =
      ({0, 1} : Finset (Fin 3)) := by
    ext i
    fin_cases i
    · simp [Order6PositivityBoundary.dominantIndices, hDomMod, hNorm0]
    · simp [Order6PositivityBoundary.dominantIndices, hDomMod, hNorm1]
    · simp [Order6PositivityBoundary.dominantIndices, hDomMod, hNorm2, h20, h21]
  have hDomPart : ∀ (x : ℝ) (n : ℕ),
      Order6PositivityBoundary.dominantPart betaStableCounter polyStableCounter x n =
        (2 : ℝ) ^ n + (-2 : ℝ) ^ n := by
    intro x n
    unfold Order6PositivityBoundary.dominantPart
    rw [hDomIdx, Finset.sum_pair h10.symm]
    have h2pow : ((2 : ℂ) ^ n).re = (2 : ℝ) ^ n := by
      have : ((2 : ℂ) ^ n) = (((2 : ℝ) ^ n : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.ofReal_re]
    have hm2pow : ((-2 : ℂ) ^ n).re = (-2 : ℝ) ^ n := by
      have : ((-2 : ℂ) ^ n) = (((-2 : ℝ) ^ n : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.ofReal_re]
    simp [betaStableCounter, polyStableCounter, h10, h2pow, hm2pow]
  have hOdd : ∀ k : ℕ,
      Order6PositivityBoundary.listRecurrence aStableCounter initStableCounter (2 * k + 1) = -1 := by
    intro k
    rw [listRecurrence_aStableCounter_eq, neg_two_pow_odd k]
    ring
  have hNotEv : ¬ (∀ᶠ n : ℕ in Filter.atTop,
      0 ≤ Order6PositivityBoundary.listRecurrence aStableCounter initStableCounter n) := by
    intro hEv
    rw [Filter.eventually_atTop] at hEv
    rcases hEv with ⟨N, hN⟩
    have hge : N ≤ 2 * N + 1 := by omega
    have hval := hN (2 * N + 1) hge
    rw [hOdd N] at hval
    omega
  refine ⟨isRecList_aStableCounter, listRecurrence_aStableCounter_eq, hClass, hDomMod, ?_, ?_, ?_,
    hOdd, hNotEv⟩
  · rw [hNorm2, hDomMod]; norm_num
  · intro x n
    rw [hDomPart x n]
    exact ⟨rfl, two_pow_add_neg_two_pow_nonneg n⟩
  · refine ⟨0, fun x _ n => ?_⟩
    rw [hDomPart x n]
    exact two_pow_add_neg_two_pow_nonneg n

/-! ## 2. Arm 2 — Orbit-Closure Recurrent Negative Lead Without Rational Independence -/

private lemma unit_re_im_bounds_local (w : ℂ) (hw : ‖w‖ = 1) :
    -1 ≤ w.re ∧ w.re ≤ 1 ∧ -1 ≤ w.im ∧ w.im ≤ 1 := by
  have hre := abs_le.mp ((Complex.abs_re_le_norm w).trans_eq hw)
  have him := abs_le.mp ((Complex.abs_im_le_norm w).trans_eq hw)
  exact ⟨hre.1, hre.2, him.1, him.2⟩

/-- **Arm 2a (`unitCircle_simultaneous_return_times`):**
For **any** dimension `s : ℕ` and **any** tuple `z : Fin s → ℂ` on the unit circle
(`∀ i, ‖z i‖ = 1`, with zero rational-independence or non-torsion assumption), for every `ε > 0`
and every threshold `N : ℕ`, there exists a return time `h : ℕ` with `N ≤ h`, `1 ≤ h`, and
`‖(z i)^h - 1‖ < ε` simultaneously for all `i : Fin s`. -/
theorem unitCircle_simultaneous_return_times {s : ℕ} (z : Fin s → ℂ)
    (hz : ∀ i : Fin s, ‖z i‖ = 1) :
    ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ h : ℕ,
      N ≤ h ∧ 1 ≤ h ∧ ∀ i : Fin s, ‖(z i) ^ h - 1‖ < ε := by
  intro ε hε N
  let S : ℕ := max N 1
  have hN_le_S : N ≤ S := le_max_left N 1
  have h1_le_S : 1 ≤ S := le_max_right N 1
  obtain ⟨M, hM⟩ := exists_nat_gt (4 / ε)
  have hMpos : 0 < M := by
    by_contra h0
    have hM0 : M = 0 := by omega
    subst hM0; simp at hM
    linarith [div_pos (show (0 : ℝ) < 4 by norm_num) hε]
  have hMRpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hMpos
  let B : ℕ := 2 * M + 2
  let K : ℕ := Fintype.card (Fin s → Fin B × Fin B) + 1
  let box : Fin K → (Fin s → Fin B × Fin B) := fun k i =>
    let w : ℂ := (z i) ^ ((k : ℕ) * S)
    let ix : ℕ := Int.toNat ⌊(w.re + 1) * (M : ℝ)⌋
    let iy : ℕ := Int.toNat ⌊(w.im + 1) * (M : ℝ)⌋
    (⟨min ix (2 * M + 1), by dsimp [B]; omega⟩,
     ⟨min iy (2 * M + 1), by dsimp [B]; omega⟩)
  have hCard : Fintype.card (Fin s → Fin B × Fin B) < Fintype.card (Fin K) := by
    simp [K]
  obtain ⟨k₁, k₂, hne, hEq⟩ := Fintype.exists_ne_map_eq_of_card_lt box hCard
  have hOrd : ∃ a b : ℕ, a < b ∧
      ∀ i : Fin s,
        min (Int.toNat ⌊(((z i) ^ (a * S)).re + 1) * (M : ℝ)⌋) (2 * M + 1) =
          min (Int.toNat ⌊(((z i) ^ (b * S)).re + 1) * (M : ℝ)⌋) (2 * M + 1) ∧
        min (Int.toNat ⌊(((z i) ^ (a * S)).im + 1) * (M : ℝ)⌋) (2 * M + 1) =
          min (Int.toNat ⌊(((z i) ^ (b * S)).im + 1) * (M : ℝ)⌋) (2 * M + 1) := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · refine ⟨k₁.val, k₂.val, hlt, fun i => ?_⟩
      have hi := congrFun hEq i
      exact ⟨congrArg (fun p => p.1.val) hi, congrArg (fun p => p.2.val) hi⟩
    · refine ⟨k₂.val, k₁.val, hgt, fun i => ?_⟩
      have hi := (congrFun hEq i).symm
      exact ⟨congrArg (fun p => p.1.val) hi, congrArg (fun p => p.2.val) hi⟩
  rcases hOrd with ⟨a, b, hab, hBoxes⟩
  let h : ℕ := (b - a) * S
  have hS_le_h : S ≤ h := by
    have hd1 : 1 ≤ b - a := by omega
    calc S = 1 * S := (one_mul S).symm
      _ ≤ (b - a) * S := Nat.mul_le_mul_right S hd1
  refine ⟨h, le_trans hN_le_S hS_le_h, le_trans h1_le_S hS_le_h, ?_⟩
  have hCoordClose : ∀ (x y : ℝ), -1 ≤ x → x ≤ 1 → -1 ≤ y → y ≤ 1 →
      min (Int.toNat ⌊(x + 1) * (M : ℝ)⌋) (2 * M + 1) =
        min (Int.toNat ⌊(y + 1) * (M : ℝ)⌋) (2 * M + 1) →
      |x - y| < 1 / (M : ℝ) := by
    intro x y hx1 hx2 hy1 hy2 hmin
    have hfx0 : 0 ≤ ⌊(x + 1) * (M : ℝ)⌋ :=
      Int.floor_nonneg.mpr (mul_nonneg (by linarith) hMRpos.le)
    have hfy0 : 0 ≤ ⌊(y + 1) * (M : ℝ)⌋ :=
      Int.floor_nonneg.mpr (mul_nonneg (by linarith) hMRpos.le)
    have hfx_le : ⌊(x + 1) * (M : ℝ)⌋ ≤ (2 * M : ℕ) := by
      rw [Int.floor_le_iff]; push_cast
      linarith [mul_le_mul_of_nonneg_right (show x + 1 ≤ 2 by linarith) hMRpos.le]
    have hfy_le : ⌊(y + 1) * (M : ℝ)⌋ ≤ (2 * M : ℕ) := by
      rw [Int.floor_le_iff]; push_cast
      linarith [mul_le_mul_of_nonneg_right (show y + 1 ≤ 2 by linarith) hMRpos.le]
    rw [min_eq_left (by omega), min_eq_left (by omega)] at hmin
    have hflEq : ⌊(x + 1) * (M : ℝ)⌋ = ⌊(y + 1) * (M : ℝ)⌋ := by omega
    have hx_lo := Int.floor_le ((x + 1) * (M : ℝ))
    have hx_hi := Int.lt_floor_add_one ((x + 1) * (M : ℝ))
    have hy_lo := Int.floor_le ((y + 1) * (M : ℝ))
    have hy_hi := Int.lt_floor_add_one ((y + 1) * (M : ℝ))
    rw [hflEq] at hx_lo hx_hi
    rw [abs_lt]
    exact ⟨by rw [← neg_div, div_lt_iff₀ hMRpos]; linarith,
           by rw [lt_div_iff₀ hMRpos]; linarith⟩
  intro i
  have hwa : ‖(z i) ^ (a * S)‖ = 1 := by rw [norm_pow, hz i, one_pow]
  have hwb : ‖(z i) ^ (b * S)‖ = 1 := by rw [norm_pow, hz i, one_pow]
  have hBa := unit_re_im_bounds_local _ hwa
  have hBb := unit_re_im_bounds_local _ hwb
  have hReDiff := hCoordClose ((z i) ^ (b * S)).re ((z i) ^ (a * S)).re
    hBb.1 hBb.2.1 hBa.1 hBa.2.1 (hBoxes i).1.symm
  have hImDiff := hCoordClose ((z i) ^ (b * S)).im ((z i) ^ (a * S)).im
    hBb.2.2.1 hBb.2.2.2 hBa.2.2.1 hBa.2.2.2 (hBoxes i).2.symm
  have hSubNorm : ‖(z i) ^ h - 1‖ = ‖(z i) ^ (b * S) - (z i) ^ (a * S)‖ := by
    have hsplit : a * S + h = b * S := by
      dsimp [h]
      rw [← Nat.add_mul, Nat.add_sub_of_le hab.le]
    have hFactor : (z i) ^ (b * S) - (z i) ^ (a * S) =
        (z i) ^ (a * S) * ((z i) ^ h - 1) := by
      rw [← hsplit, pow_add]
      ring
    rw [hFactor, norm_mul, hwa, one_mul]
  rw [hSubNorm]
  have hL1 := Complex.norm_le_abs_re_add_abs_im ((z i) ^ (b * S) - (z i) ^ (a * S))
  simp only [Complex.sub_re, Complex.sub_im] at hL1
  have h2M_lt : 2 / (M : ℝ) < ε := by
    have : 4 < (M : ℝ) * ε := (div_lt_iff₀ hε).mp hM
    rw [div_lt_iff₀ hMRpos]
    linarith
  have hTwoDiv : (1 : ℝ) / (M : ℝ) + 1 / (M : ℝ) = 2 / (M : ℝ) := by ring
  linarith

/-- **Arm 2b (`singleNegativeLead_implies_frequently_neg_and_not_ultimatePositivity`):**
Let `F n = ∑ i : Fin s, Re(c_i * z_i^n)` be any top-degree trigonometric polynomial lead with
`∀ i, ‖z i‖ = 1` (with zero rational-independence hypothesis). If `F m₀ < 0` at even a single
natural index `m₀ : ℕ`, then there exists a uniform margin `η > 0` such that `F n ≤ -η` frequently,
and consequently every sequence `u n = R^n * n^κ * (F n + rem n)` (`R > 0`, `rem n → 0`) satisfies
`∃ᶠ n in atTop, u n < 0` and fails `UltimatePositivity`. -/
theorem singleNegativeLead_implies_frequently_neg_and_not_ultimatePositivity
    {s : ℕ} (c z : Fin s → ℂ) (hz : ∀ i : Fin s, ‖z i‖ = 1)
    (hNeg : ∃ m₀ : ℕ, (∑ i : Fin s, ((c i) * (z i) ^ m₀).re) < 0) :
    let F : ℕ → ℝ := fun n => ∑ i : Fin s, ((c i) * (z i) ^ n).re
    ∃ η : ℝ, 0 < η ∧
      (∃ᶠ n : ℕ in Filter.atTop, F n ≤ -η) ∧
      ∀ (u : ℕ → ℝ) (R : ℝ) (κ : ℕ) (rem : ℕ → ℝ),
        0 < R →
        Filter.Tendsto rem Filter.atTop (𝓝 0) →
        (∀ᶠ n : ℕ in Filter.atTop, u n = R ^ n * (n : ℝ) ^ κ * (F n + rem n)) →
        (∃ᶠ n : ℕ in Filter.atTop, u n < 0) ∧ ¬ (∀ᶠ n : ℕ in Filter.atTop, 0 ≤ u n) := by
  intro F
  rcases hNeg with ⟨m₀, hm₀⟩
  change F m₀ < 0 at hm₀
  let η : ℝ := (- F m₀) / 2
  have hη_pos : 0 < η := by dsimp [η]; linarith
  let C_sum : ℝ := (∑ i : Fin s, ‖c i‖) + 1
  have hC_nonneg : 0 ≤ ∑ i : Fin s, ‖c i‖ :=
    Finset.sum_nonneg (fun i _ => norm_nonneg (c i))
  have hC_pos : 0 < C_sum := by dsimp [C_sum]; linarith
  let ε : ℝ := η / C_sum
  have hε_pos : 0 < ε := div_pos hη_pos hC_pos
  have hFreqF : ∃ᶠ n : ℕ in Filter.atTop, F n ≤ -η := by
    rw [Filter.frequently_atTop]
    intro N
    obtain ⟨h, hN_le, _h1_le, hClose⟩ := unitCircle_simultaneous_return_times z hz ε hε_pos N
    refine ⟨m₀ + h, by omega, ?_⟩
    have hDiff : F (m₀ + h) - F m₀ =
        ∑ i : Fin s, ((c i) * (z i) ^ m₀ * ((z i) ^ h - 1)).re := by
      dsimp [F]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Complex.sub_re]
      congr 1
      rw [pow_add]
      ring
    have hBoundSum :
        (∑ i : Fin s, ((c i) * (z i) ^ m₀ * ((z i) ^ h - 1)).re) ≤
          (∑ i : Fin s, ‖c i‖) * ε := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => ?_
      have h1 : ((c i) * (z i) ^ m₀ * ((z i) ^ h - 1)).re ≤
          ‖(c i) * (z i) ^ m₀ * ((z i) ^ h - 1)‖ :=
        Complex.re_le_norm _
      have h2 : ‖(c i) * (z i) ^ m₀ * ((z i) ^ h - 1)‖ =
          ‖c i‖ * ‖(z i) ^ h - 1‖ := by
        rw [norm_mul, norm_mul, norm_pow, hz i, one_pow, mul_one]
      have h3 : ‖c i‖ * ‖(z i) ^ h - 1‖ ≤ ‖c i‖ * ε :=
        mul_le_mul_of_nonneg_left (hClose i).le (norm_nonneg _)
      linarith
    have hStrict : (∑ i : Fin s, ‖c i‖) * ε < η := by
      have hlt : (∑ i : Fin s, ‖c i‖) * ε < C_sum * ε :=
        mul_lt_mul_of_pos_right (by dsimp [C_sum]; linarith) hε_pos
      have hcancel : C_sum * ε = η := by
        dsimp [ε]
        exact mul_div_cancel₀ η hC_pos.ne'
      linarith
    have hFm0 : F m₀ = -(2 * η) := by dsimp [η]; ring
    linarith
  refine ⟨η, hη_pos, hFreqF, ?_⟩
  intro u R κ rem hR hRem hDecomp
  have hRemSmall : ∀ᶠ n : ℕ in Filter.atTop, |rem n| < η / 2 := by
    have hball : Metric.ball (0 : ℝ) (η / 2) ∈ 𝓝 (0 : ℝ) :=
      Metric.ball_mem_nhds 0 (half_pos hη_pos)
    filter_upwards [hRem hball] with n hn
    simpa [Real.dist_eq] using hn
  have hEvGood : ∀ᶠ n : ℕ in Filter.atTop,
      1 ≤ n ∧ |rem n| < η / 2 ∧ u n = R ^ n * (n : ℝ) ^ κ * (F n + rem n) := by
    filter_upwards [Filter.eventually_ge_atTop 1, hRemSmall, hDecomp] with n h1 h2 h3
    exact ⟨h1, h2, h3⟩
  have hFreqNeg : ∃ᶠ n : ℕ in Filter.atTop, u n < 0 := by
    refine (hFreqF.and_eventually hEvGood).mono ?_
    rintro n ⟨hFn, hn1, hRemLt, hEq⟩
    have hRn : 0 < R ^ n := pow_pos hR n
    have hnκ : 0 < (n : ℝ) ^ κ := pow_pos (Nat.cast_pos.mpr (by omega)) κ
    have hRemHi : rem n < η / 2 := (abs_lt.mp hRemLt).2
    have hSumNeg : F n + rem n < 0 := by linarith
    rw [hEq]
    exact mul_neg_of_pos_of_neg (mul_pos hRn hnκ) hSumNeg
  refine ⟨hFreqNeg, ?_⟩
  intro hEvNonneg
  exact hFreqNeg (hEvNonneg.mono fun _ h => not_lt_of_ge h)

/-- Two-variable trigonometric polynomial `G(w_1, w_2) = Re(w_1^2 - w_2) + 1/2` separating the
ambient 2-torus `(S^1)^2` from the dependent orbit `(z^n, (z^2)^n)`. -/
def ambientTorusTrigPoly (w₁ w₂ : ℂ) : ℝ :=
  (w₁ ^ 2 - w₂).re + 1 / 2

/-- **Arm 2c (`ambientTorus_spurious_negative_counterexample`):**
`ambientTorusTrigPoly` attains `-3/2 < 0` at `(i, 1) ∈ (S^1)^2` on the ambient 2-torus, yet along
every dependent orbit `(z^n, (z^2)^n)` (`‖z‖ = 1`) it is identically `1/2 > 0` for all `n : ℕ`. -/
theorem ambientTorus_spurious_negative_counterexample :
    ‖Complex.I‖ = 1 ∧
    ‖(1 : ℂ)‖ = 1 ∧
    ambientTorusTrigPoly Complex.I 1 = -3 / 2 ∧
    ambientTorusTrigPoly Complex.I 1 < 0 ∧
    ∀ z : ℂ, ‖z‖ = 1 →
      ‖z ^ 2‖ = 1 ∧
      ∀ n : ℕ,
        ambientTorusTrigPoly (z ^ n) ((z ^ 2) ^ n) = 1 / 2 ∧
        0 < ambientTorusTrigPoly (z ^ n) ((z ^ 2) ^ n) := by
  have hI : ‖Complex.I‖ = 1 := Complex.norm_I
  have h1 : ‖(1 : ℂ)‖ = 1 := norm_one
  have hAmbVal : ambientTorusTrigPoly Complex.I 1 = -3 / 2 := by
    unfold ambientTorusTrigPoly
    rw [Complex.I_sq]
    norm_num
  refine ⟨hI, h1, hAmbVal, by rw [hAmbVal]; norm_num, ?_⟩
  intro z hz
  refine ⟨by rw [norm_pow, hz, one_pow], fun n => ?_⟩
  have hEqPow : (z ^ n) ^ 2 = (z ^ 2) ^ n := by
    rw [← pow_mul, ← pow_mul, mul_comm]
  have hOrbVal : ambientTorusTrigPoly (z ^ n) ((z ^ 2) ^ n) = 1 / 2 := by
    unfold ambientTorusTrigPoly
    rw [hEqPow, sub_self, Complex.zero_re, zero_add]
  exact ⟨hOrbVal, by rw [hOrbVal]; norm_num⟩

/-! ## 3. Arm 3 — Geometric Subdominant-Tail Rescaling for `|B| > π * A` -/

/-- **Arm 3a (`geometric_subdominant_tail_rescaled_tendsto_zero`):**
Whenever `0 < R`, `0 ≤ M`, `0 ≤ r < R`, and `|E_raw n| ≤ M * r^n` eventually, the normalized
degree-1 rescaled remainder `(n : ℝ) * (E_raw n / R^n)` converges to `0`. -/
theorem geometric_subdominant_tail_rescaled_tendsto_zero
    {E_raw : ℕ → ℝ} {R M r : ℝ}
    (hR : 0 < R) (_hM : 0 ≤ M) (hr0 : 0 ≤ r) (hrR : r < R)
    (hBound : ∀ᶠ n : ℕ in Filter.atTop, |E_raw n| ≤ M * r ^ n) :
    Filter.Tendsto (fun n : ℕ => (n : ℝ) * (E_raw n / R ^ n)) Filter.atTop (𝓝 0) := by
  let s : ℝ := r / R
  have hs0 : 0 ≤ s := div_nonneg hr0 hR.le
  have hs1 : s < 1 := (div_lt_one hR).mpr hrR
  have hBase : Filter.Tendsto (fun n : ℕ => M * ((n : ℝ) * s ^ n)) Filter.atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_const_nhds (x := M)).mul (tendsto_self_mul_const_pow_of_lt_one hs0 hs1)
  refine squeeze_zero_norm' ?_ hBase
  filter_upwards [hBound] with n hn
  have hRn_pos : 0 < R ^ n := pow_pos hR n
  have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hn_nn, abs_div, abs_of_pos hRn_pos]
  calc (n : ℝ) * (|E_raw n| / R ^ n)
      ≤ (n : ℝ) * ((M * r ^ n) / R ^ n) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hn hRn_pos.le) hn_nn
    _ = M * ((n : ℝ) * s ^ n) := by
        dsimp [s]
        rw [div_pow]
        ring

private lemma norm_exp_ofReal_mul_I_eq_one (θ : ℝ) :
    ‖Complex.exp ((θ : ℂ) * Complex.I)‖ = 1 := by
  rw [Complex.norm_def]
  have hns : Complex.normSq (Complex.exp ((θ : ℂ) * Complex.I)) = 1 := by
    rw [Complex.normSq_apply, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
      ← sq, ← sq, Real.cos_sq_add_sin_sq]
  rw [hns, Real.sqrt_one]

/-- **Arm 3b (`not_eventually_nonneg_of_gt_pi_mul_with_geometric_tail`):**
For any unnormalized sequence
`u n = R^n * ((A * n + C) * (1 - cos(2π(nα - β))) + B * sin(2π(nα - β))) + E_raw n`
with `R > 0`, `A > 0`, `π * A < |B|`, `Irrational α`, and geometric subdominant bound
`|E_raw n| ≤ M * r^n` (`0 ≤ M`, `0 ≤ r < R`), the rescaled remainder satisfies
`(n : ℝ) * (E_raw n / R^n) → 0` and `u` fails `UltimatePositivity`
(`¬ ∀ᶠ n in atTop, 0 ≤ u n`). -/
theorem not_eventually_nonneg_of_gt_pi_mul_with_geometric_tail
    {u E_raw : ℕ → ℝ} {R A B C α β : ℝ}
    (hR : 0 < R) (hA : 0 < A) (hBA : Real.pi * A < |B|) (hα : Irrational α)
    (hDecomp : ∀ᶠ n : ℕ in Filter.atTop,
      u n = R ^ n *
        ((A * (n : ℝ) + C) * (1 - Real.cos (2 * Real.pi * ((n : ℝ) * α - β))) +
          B * Real.sin (2 * Real.pi * ((n : ℝ) * α - β))) + E_raw n)
    (hGeom : ∃ M : ℝ, 0 ≤ M ∧ ∃ r : ℝ, 0 ≤ r ∧ r < R ∧
      ∀ᶠ n : ℕ in Filter.atTop, |E_raw n| ≤ M * r ^ n) :
    Filter.Tendsto (fun n : ℕ => (n : ℝ) * (E_raw n / R ^ n)) Filter.atTop (𝓝 0) ∧
    ¬ (∀ᶠ n : ℕ in Filter.atTop, 0 ≤ u n) := by
  rcases hGeom with ⟨M, hM, r, hr0, hrR, hBound⟩
  have hTend : Filter.Tendsto (fun n : ℕ => (n : ℝ) * (E_raw n / R ^ n))
      Filter.atTop (𝓝 0) :=
    geometric_subdominant_tail_rescaled_tendsto_zero hR hM hr0 hrR hBound
  refine ⟨hTend, ?_⟩
  let l : ℂ := Complex.exp (((2 * Real.pi * α : ℝ) : ℂ) * Complex.I)
  let z : ℂ := Complex.exp (((2 * Real.pi * β : ℝ) : ℂ) * Complex.I)
  have hl : ‖l‖ = 1 := norm_exp_ofReal_mul_I_eq_one (2 * Real.pi * α)
  have hz : ‖z‖ = 1 := norm_exp_ofReal_mul_I_eq_one (2 * Real.pi * β)
  have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hnt : ∀ k : ℕ, 1 ≤ k → l ^ k ≠ 1 := by
    intro k hk hlk
    dsimp [l] at hlk
    rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff] at hlk
    rcases hlk with ⟨m, hm⟩
    have him := congrArg Complex.im hm
    simp only [Complex.mul_im, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
      Complex.intCast_re, Complex.intCast_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.re_ofNat, Complex.im_ofNat, mul_one, mul_zero, add_zero, zero_mul, sub_zero] at him
    have hkα : (k : ℝ) * α = (m : ℝ) := by
      have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
      nlinarith
    have hk_ne : ((k : ℤ) : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
    have hrat : α = (m : ℝ) / ((k : ℤ) : ℝ) := by
      rw [eq_div_iff hk_ne]
      push_cast
      linarith
    exact hα.ne_rational m (k : ℤ) hrat
  have hTrig : ∀ n : ℕ,
      (l ^ n / z).re = Real.cos (2 * Real.pi * ((n : ℝ) * α - β)) ∧
      (l ^ n / z).im = Real.sin (2 * Real.pi * ((n : ℝ) * α - β)) := by
    intro n
    have hexp : l ^ n / z =
        Complex.exp (((2 * Real.pi * ((n : ℝ) * α - β) : ℝ) : ℂ) * Complex.I) := by
      dsimp [l, z]
      rw [← Complex.exp_nat_mul, ← Complex.exp_sub]
      congr 1
      push_cast
      ring
    rw [hexp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    exact ⟨rfl, rfl⟩
  intro hEvU
  have hEvNorm : ∀ᶠ n : ℕ in Filter.atTop,
      0 ≤ R ^ n * ((A * (n : ℝ) + C) * (1 - (l ^ n / z).re) +
        B * (l ^ n / z).im + (E_raw n / R ^ n)) := by
    filter_upwards [hEvU, hDecomp] with n hn hEq
    have hRn_ne : R ^ n ≠ 0 := (pow_pos hR n).ne'
    rw [(hTrig n).1, (hTrig n).2, mul_add, mul_div_cancel₀ _ hRn_ne, ← hEq]
    exact hn
  exact Order6CriticalThresholdPi.not_eventually_nonneg_of_gt_pi_mul_with_subdominant_tail
    hl hz hnt C hR hA hBA hTend hEvNorm

/-! ## 4. Arm 4 — Two-Sided Subdominant-Tail Band Sandwich & Exact Tail-Free Specialization -/

/-- Definite negative core `{n | H n < -η n}` guaranteed to make `R^n * H n + E_raw n < 0`
whenever `|E_raw n| ≤ R^n * η n`. -/
def InnerDefiniteNegSet (H η : ℕ → ℝ) : Set ℕ :=
  {n : ℕ | H n < -η n}

/-- Potential negative outer envelope `{n | H n < η n}` outside which `R^n * H n + E_raw n ≥ 0`
whenever `|E_raw n| ≤ R^n * η n`. -/
def OuterPotentialNegSet (H η : ℕ → ℝ) : Set ℕ :=
  {n : ℕ | H n < η n}

/-- Subdominant ambiguity band `{n | |H n| ≤ η n}` separating `InnerDefiniteNegSet` and
`OuterPotentialNegSet`. -/
def AmbiguityBandSet (H η : ℕ → ℝ) : Set ℕ :=
  {n : ℕ | |H n| ≤ η n}

/-- **Arm 4a (`critical_tail_band_sandwich`):**
For `u n = R^n * H n + E_raw n` eventually (`R > 0`) with `|E_raw n| ≤ R^n * η n` eventually:
1. If `(InnerDefiniteNegSet H η).Infinite`, then `∃ᶠ n in atTop, u n < 0` and
   `¬ (∀ᶠ n in atTop, 0 ≤ u n)`.
2. If `(OuterPotentialNegSet H η).Finite`, then `∀ᶠ n in atTop, 0 ≤ u n`. -/
theorem critical_tail_band_sandwich
    {u H η E_raw : ℕ → ℝ} {R : ℝ}
    (hR : 0 < R)
    (hDecomp : ∀ᶠ n : ℕ in Filter.atTop, u n = R ^ n * H n + E_raw n)
    (hTail : ∀ᶠ n : ℕ in Filter.atTop, |E_raw n| ≤ R ^ n * η n) :
    ((InnerDefiniteNegSet H η).Infinite →
      (∃ᶠ n : ℕ in Filter.atTop, u n < 0) ∧ ¬ (∀ᶠ n : ℕ in Filter.atTop, 0 ≤ u n)) ∧
    ((OuterPotentialNegSet H η).Finite →
      (∀ᶠ n : ℕ in Filter.atTop, 0 ≤ u n)) := by
  constructor
  · intro hInf
    have hFreqInner : ∃ᶠ n : ℕ in Filter.atTop, n ∈ InnerDefiniteNegSet H η := by
      rw [Filter.frequently_atTop]
      intro N
      have hDiffInf : (InnerDefiniteNegSet H η \ (Finset.range N : Set ℕ)).Infinite :=
        hInf.sdiff (Finset.finite_toSet (Finset.range N))
      obtain ⟨n, hnMem, hnNotRange⟩ := hDiffInf.nonempty
      have hN_le : N ≤ n := by
        rw [Finset.mem_coe, Finset.mem_range] at hnNotRange
        omega
      exact ⟨n, hN_le, hnMem⟩
    have hEv : ∀ᶠ n : ℕ in Filter.atTop,
        u n = R ^ n * H n + E_raw n ∧ |E_raw n| ≤ R ^ n * η n :=
      hDecomp.and hTail
    have hFreqNeg : ∃ᶠ n : ℕ in Filter.atTop, u n < 0 := by
      refine (hFreqInner.and_eventually hEv).mono ?_
      rintro n ⟨hInner, hEq, hAbs⟩
      change H n < -η n at hInner
      have hRn : 0 < R ^ n := pow_pos hR n
      have hDomLt : R ^ n * H n < -(R ^ n * η n) := by
        have hm := mul_lt_mul_of_pos_left hInner hRn
        linarith
      have hRawHi : E_raw n ≤ R ^ n * η n := (abs_le.mp hAbs).2
      rw [hEq]
      linarith
    refine ⟨hFreqNeg, fun hEvNn => hFreqNeg (hEvNn.mono fun _ h => not_lt_of_ge h)⟩
  · intro hFinOuter
    obtain ⟨B, hB⟩ := hFinOuter.bddAbove
    have hAfterB : ∀ᶠ n : ℕ in Filter.atTop, η n ≤ H n := by
      rw [Filter.eventually_atTop]
      refine ⟨B + 1, fun n hn => ?_⟩
      by_contra hNot
      push Not at hNot
      have hle : n ≤ B := hB hNot
      omega
    filter_upwards [hDecomp, hTail, hAfterB] with n hEq hAbs hGe
    have hRn : 0 < R ^ n := pow_pos hR n
    have hDomGe : R ^ n * η n ≤ R ^ n * H n := mul_le_mul_of_nonneg_left hGe hRn.le
    have hRawLo : -(R ^ n * η n) ≤ E_raw n := (abs_le.mp hAbs).1
    rw [hEq]
    linarith

/-- **Arm 4b (`critical_tail_band_iff_of_finite_ambiguity`):**
Whenever `∀ n, 0 ≤ η n` and `(AmbiguityBandSet H η).Finite`, `UltimatePositivity` of
`u n = R^n * H n + E_raw n` (`|E_raw n| ≤ R^n * η n`) is equivalent **both** to
`(InnerDefiniteNegSet H η).Finite` and to finiteness of the unperturbed dominant negative set
`{n : ℕ | H n < 0}.Finite`. -/
theorem critical_tail_band_iff_of_finite_ambiguity
    {u H η E_raw : ℕ → ℝ} {R : ℝ}
    (hR : 0 < R) (hη : ∀ n : ℕ, 0 ≤ η n)
    (hDecomp : ∀ᶠ n : ℕ in Filter.atTop, u n = R ^ n * H n + E_raw n)
    (hTail : ∀ᶠ n : ℕ in Filter.atTop, |E_raw n| ≤ R ^ n * η n)
    (hAmb : (AmbiguityBandSet H η).Finite) :
    ((∀ᶠ n : ℕ in Filter.atTop, 0 ≤ u n) ↔ (InnerDefiniteNegSet H η).Finite) ∧
    ((∀ᶠ n : ℕ in Filter.atTop, 0 ≤ u n) ↔ {n : ℕ | H n < 0}.Finite) := by
  obtain ⟨hPart1, hPart2⟩ := critical_tail_band_sandwich hR hDecomp hTail
  have hOuterSub : OuterPotentialNegSet H η ⊆ InnerDefiniteNegSet H η ∪ AmbiguityBandSet H η := by
    intro n hn
    change H n < η n at hn
    rcases lt_or_ge (H n) (-η n) with hlt | hge
    · exact Or.inl hlt
    · exact Or.inr (abs_le.mpr ⟨hge, hn.le⟩)
  have hInnerSubZero : InnerDefiniteNegSet H η ⊆ {n : ℕ | H n < 0} := by
    intro n hn
    change H n < -η n at hn
    have h0 : 0 ≤ η n := hη n
    change H n < 0
    linarith
  have hZeroSubOuter : {n : ℕ | H n < 0} ⊆ OuterPotentialNegSet H η := by
    intro n hn
    change H n < 0 at hn
    have h0 : 0 ≤ η n := hη n
    change H n < η n
    linarith
  have hIffInner : (∀ᶠ n : ℕ in Filter.atTop, 0 ≤ u n) ↔ (InnerDefiniteNegSet H η).Finite := by
    constructor
    · intro hEv
      by_contra hNotFin
      exact (hPart1 hNotFin).2 hEv
    · intro hInnerFin
      exact hPart2 ((hInnerFin.union hAmb).subset hOuterSub)
  refine ⟨hIffInner, ?_⟩
  rw [hIffInner]
  constructor
  · intro hInnerFin
    exact ((hInnerFin.union hAmb).subset hOuterSub).subset hZeroSubOuter
  · intro hZeroFin
    exact hZeroFin.subset hInnerSubZero

/-- **Arm 4c (`critical_zero_tail_specialization`):**
At `E_raw = 0, η = 0` on the general inhomogeneous critical dominant form
`H n = (A * n + C) * (1 - cos(2π(nα - β))) + B * sin(2π(nα - β))` (`R > 0, A > 0, B ≠ 0`),
the inner and outer band sets coincide (`InnerDefiniteNegSet = OuterPotentialNegSet`), and
`UltimatePositivity` reduces directly to
`Order6InhomogeneousThreshold.InhomExceedanceSet A B C α β` finiteness. -/
theorem critical_zero_tail_specialization {R A B C α β : ℝ}
    (hR : 0 < R) (hA : 0 < A) (hB : B ≠ 0) :
    let H : ℕ → ℝ := fun n =>
      (A * (n : ℝ) + C) * (1 - Real.cos (2 * Real.pi * ((n : ℝ) * α - β))) +
        B * Real.sin (2 * Real.pi * ((n : ℝ) * α - β))
    InnerDefiniteNegSet H (fun _ => 0) = OuterPotentialNegSet H (fun _ => 0) ∧
    ((∀ᶠ n : ℕ in Filter.atTop, 0 ≤ R ^ n * H n) ↔
      (InnerDefiniteNegSet H (fun _ => 0)).Finite) ∧
    ((∀ᶠ n : ℕ in Filter.atTop, 0 ≤ R ^ n * H n) ↔
      (Order6InhomogeneousThreshold.InhomExceedanceSet A B C α β).Finite) := by
  intro H
  have hBandEq : InnerDefiniteNegSet H (fun _ => 0) = OuterPotentialNegSet H (fun _ => 0) := by
    ext n
    simp [InnerDefiniteNegSet, OuterPotentialNegSet]
  have hDecomp0 : ∀ᶠ n : ℕ in Filter.atTop, R ^ n * H n = R ^ n * H n + (0 : ℝ) :=
    Filter.Eventually.of_forall fun _ => (add_zero _).symm
  have hTail0 : ∀ᶠ n : ℕ in Filter.atTop, |(0 : ℝ)| ≤ R ^ n * (0 : ℝ) :=
    Filter.Eventually.of_forall fun _ => by simp
  obtain ⟨hP1, hP2⟩ := critical_tail_band_sandwich hR hDecomp0 hTail0
  have hIff1 : (∀ᶠ n : ℕ in Filter.atTop, 0 ≤ R ^ n * H n) ↔
      (InnerDefiniteNegSet H (fun _ => 0)).Finite := by
    constructor
    · intro hEv
      by_contra hInf
      exact (hP1 hInf).2 hEv
    · intro hFin
      rw [hBandEq] at hFin
      exact hP2 hFin
  have hIff2 : (∀ᶠ n : ℕ in Filter.atTop, 0 ≤ R ^ n * H n) ↔
      (Order6InhomogeneousThreshold.InhomExceedanceSet A B C α β).Finite :=
    Order6InhomogeneousThreshold.inhomCritSeq_ultimatePositivity_iff_exceedance_finite hR hA hB
  exact ⟨hBandEq, hIff1, hIff2⟩

/-! ## 5. Arm 5 — Stock-Mathlib `LinearRecurrence ℤ` Bridge & Unified Master Capstone -/

/-- Canonical stock-Mathlib `LinearRecurrence ℤ` attached to a coefficient list `a : List ℤ`. -/
def toMathlibLinearRecurrence (a : List ℤ) : LinearRecurrence ℤ where
  order := a.length
  coeffs := fun i => a.get i

private lemma list_zipWith_mul_sum_eq_fin_sum :
    ∀ (x y : List ℤ) (hy : y.length = x.length),
      (List.zipWith (· * ·) x y).sum =
        ∑ i : Fin x.length, x.get i * y.get ⟨i.val, by rw [hy]; exact i.isLt⟩
  | [], [], _ => by simp
  | [], _ :: _, hy => by simp at hy
  | _ :: _, [], hy => by simp at hy
  | hx :: tx, hy_hd :: ty, hy => by
      have hty : ty.length = tx.length := by simp at hy; exact hy
      rw [List.zipWith_cons_cons, List.sum_cons, list_zipWith_mul_sum_eq_fin_sum tx ty hty]
      exact (Fin.sum_univ_succ (fun i : Fin (tx.length + 1) =>
        (hx :: tx).get i * (hy_hd :: ty).get ⟨i.val, by rw [hy]; exact i.isLt⟩)).symm

private lemma recurrenceStep_length_eq (a w : List ℤ) (hd : 0 < a.length) (hw : w.length = a.length) :
    (Order6PositivityBoundary.recurrenceStep a w).length = a.length := by
  cases w with
  | nil => simp at hw; omega
  | cons x xs =>
      simp only [Order6PositivityBoundary.recurrenceStep, List.tail_cons, List.length_append,
        List.length_singleton]
      simp at hw
      exact hw

private lemma iterate_recurrenceStep_length (a init : List ℤ) (hd : 0 < a.length)
    (hInit : init.length = a.length) :
    ∀ n : ℕ, ((Order6PositivityBoundary.recurrenceStep a)^[n] init).length = a.length
  | 0 => hInit
  | n + 1 => by
      rw [Function.iterate_succ_apply']
      exact recurrenceStep_length_eq a _ hd (iterate_recurrenceStep_length a init hd hInit n)

private lemma headD_eq_getElem_zero (w : List ℤ) (hw : 0 < w.length) :
    w.headD 0 = w[0]'hw := by
  cases w with
  | nil => simp at hw
  | cons x xs => rfl

private lemma recurrenceStep_getElem_shift (a w : List ℤ) (hw : w.length = a.length)
    {j : ℕ} (hj : j + 1 < a.length) :
    (Order6PositivityBoundary.recurrenceStep a w)[j]'(by
      rw [recurrenceStep_length_eq a w (by omega) hw]; omega) =
      w[j + 1]'(by omega) := by
  cases w with
  | nil => simp at hw; omega
  | cons x xs =>
      have hxs : xs.length + 1 = a.length := by simpa using hw
      have hj_xs : j < xs.length := by omega
      simp only [Order6PositivityBoundary.recurrenceStep, List.tail_cons]
      rw [List.getElem_append_left hj_xs]
      rfl

private lemma recurrenceStep_getElem_last (a w : List ℤ) (hd : 0 < a.length)
    (hw : w.length = a.length) :
    (Order6PositivityBoundary.recurrenceStep a w)[a.length - 1]'(by
      rw [recurrenceStep_length_eq a w hd hw]; omega) =
      (List.zipWith (· * ·) a w).sum := by
  cases w with
  | nil => simp at hw; omega
  | cons x xs =>
      have hxs : xs.length = a.length - 1 := by simp at hw; omega
      simp only [Order6PositivityBoundary.recurrenceStep, List.tail_cons]
      have hge : xs.length ≤ a.length - 1 := by omega
      rw [List.getElem_append_right hge]
      have hidx : a.length - 1 - xs.length = 0 := by omega
      simp [hidx]

private lemma iterate_recurrenceStep_getElem (a init : List ℤ) (hd : 0 < a.length)
    (hInit : init.length = a.length) :
    ∀ (j : ℕ) (hj : j < a.length) (n : ℕ),
      ((Order6PositivityBoundary.recurrenceStep a)^[n] init)[j]'(by
        rw [iterate_recurrenceStep_length a init hd hInit n]; exact hj) =
        Order6PositivityBoundary.listRecurrence a init (n + j)
  | 0, hj, n => by
      unfold Order6PositivityBoundary.listRecurrence
      simp only [Nat.add_zero]
      exact (headD_eq_getElem_zero _
        (by rw [iterate_recurrenceStep_length a init hd hInit n]; exact hd)).symm
  | j + 1, hj, n => by
      have ih := iterate_recurrenceStep_getElem a init hd hInit j (by omega) (n + 1)
      have hstep : ((Order6PositivityBoundary.recurrenceStep a)^[n + 1] init) =
          Order6PositivityBoundary.recurrenceStep a
            ((Order6PositivityBoundary.recurrenceStep a)^[n] init) :=
        Function.iterate_succ_apply' _ n init
      have hshift := recurrenceStep_getElem_shift a
        ((Order6PositivityBoundary.recurrenceStep a)^[n] init)
        (iterate_recurrenceStep_length a init hd hInit n) hj
      have hEqIdx : (n + 1) + j = n + (j + 1) := by omega
      rw [← hEqIdx, ← ih]
      simpa only [hstep] using hshift.symm

private lemma iterate_nil_headD :
    ∀ n : ℕ, ((Order6PositivityBoundary.recurrenceStep [])^[n] ([])).headD 0 = 0
  | 0 => rfl
  | 1 => rfl
  | n + 2 => by
      have h1 : (Order6PositivityBoundary.recurrenceStep [])^[1] ([]) = [0] := rfl
      have hfix : ∀ k : ℕ, (Order6PositivityBoundary.recurrenceStep [])^[k] [0] = [0] := by
        intro k
        induction k with
        | zero => rfl
        | succ k ih =>
            rw [Function.iterate_succ_apply', ih]
            rfl
      have hsplit : (Order6PositivityBoundary.recurrenceStep [])^[n + 2] ([]) =
          (Order6PositivityBoundary.recurrenceStep [])^[n + 1]
            ((Order6PositivityBoundary.recurrenceStep [])^[1] ([])) := by
        rw [← Function.iterate_add_apply]
      rw [hsplit, h1, hfix (n + 1)]
      rfl

/-- **Arm 5a (`listRecurrence_isSolution_linearRecurrence`):**
For every coefficient list `a : List ℤ` and initial vector `init : List ℤ` with
`init.length = a.length` (in particular whenever `IsRecList a init` holds),
`Order6PositivityBoundary.listRecurrence a init` is a genuine stock-Mathlib
`(toMathlibLinearRecurrence a).IsSolution`. -/
theorem listRecurrence_isSolution_linearRecurrence {a init : List ℤ}
    (hInit : init.length = a.length) :
    (toMathlibLinearRecurrence a).IsSolution
      (Order6PositivityBoundary.listRecurrence a init) := by
  rcases Nat.eq_zero_or_pos a.length with hlen0 | hd
  · have ha : a = [] := List.eq_nil_of_length_eq_zero hlen0
    have hi : init = [] := List.eq_nil_of_length_eq_zero (hInit.trans hlen0)
    subst ha; subst hi
    intro n
    change Order6PositivityBoundary.listRecurrence [] [] (n + 0) =
      ∑ i : Fin 0, ([] : List ℤ).get i * Order6PositivityBoundary.listRecurrence [] [] (n + i.val)
    rw [Nat.add_zero, Finset.univ_eq_empty, Finset.sum_empty]
    exact iterate_nil_headD n
  · intro n
    dsimp [toMathlibLinearRecurrence]
    let w_n := (Order6PositivityBoundary.recurrenceStep a)^[n] init
    have hw_len : w_n.length = a.length := iterate_recurrenceStep_length a init hd hInit n
    have hLast1 :
        ((Order6PositivityBoundary.recurrenceStep a)^[n + 1] init)[a.length - 1]'(by
          rw [iterate_recurrenceStep_length a init hd hInit (n + 1)]; omega) =
          Order6PositivityBoundary.listRecurrence a init (n + a.length) := by
      have hIt := iterate_recurrenceStep_getElem a init hd hInit (a.length - 1) (by omega) (n + 1)
      have hIdx : (n + 1) + (a.length - 1) = n + a.length := by omega
      rwa [hIdx] at hIt
    have hLast2 :
        ((Order6PositivityBoundary.recurrenceStep a)^[n + 1] init)[a.length - 1]'(by
          rw [iterate_recurrenceStep_length a init hd hInit (n + 1)]; omega) =
          (List.zipWith (· * ·) a w_n).sum := by
      have hstep : (Order6PositivityBoundary.recurrenceStep a)^[n + 1] init =
          Order6PositivityBoundary.recurrenceStep a w_n :=
        Function.iterate_succ_apply' _ n init
      simpa only [hstep] using recurrenceStep_getElem_last a w_n hd hw_len
    rw [← hLast1, hLast2, list_zipWith_mul_sum_eq_fin_sum a w_n hw_len]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    have hEntry := iterate_recurrenceStep_getElem a init hd hInit i.val i.isLt n
    simpa [List.get_eq_getElem, w_n] using hEntry

/-- **Arm 5b (`listRecurrence_eq_mkSol`):**
`Order6PositivityBoundary.listRecurrence a init` coincides across all `n : ℕ` with Mathlib's
canonical `(toMathlibLinearRecurrence a).mkSol` seeded by `init`. -/
theorem listRecurrence_eq_mkSol {a init : List ℤ} (hInit : init.length = a.length) :
    Order6PositivityBoundary.listRecurrence a init =
      (toMathlibLinearRecurrence a).mkSol
        (fun i : Fin (toMathlibLinearRecurrence a).order =>
          init.get ⟨i.val, by rw [hInit]; exact i.isLt⟩) := by
  refine (toMathlibLinearRecurrence a).eq_mk_of_is_sol_of_eq_init'
    (listRecurrence_isSolution_linearRecurrence hInit) ?_
  intro i
  have hd : 0 < a.length := Nat.zero_lt_of_lt i.isLt
  have h0 := iterate_recurrenceStep_getElem a init hd hInit i.val i.isLt 0
  rw [Nat.zero_add] at h0
  rw [← h0]
  rfl

/-- Exact agreement between Mathlib's `LinearRecurrence.charPoly` (mapped from `ℤ[X]` to `ℚ[X]`)
and `Order6PositivityBoundary.recurrenceCharPoly`. -/
theorem toMathlibLinearRecurrence_charPoly_map_rat (a : List ℤ) :
    Polynomial.map (Int.castRingHom ℚ) (toMathlibLinearRecurrence a).charPoly =
      Order6PositivityBoundary.recurrenceCharPoly (fun i : Fin a.length => a.get i) := by
  unfold LinearRecurrence.charPoly Order6PositivityBoundary.recurrenceCharPoly
    toMathlibLinearRecurrence
  dsimp only
  rw [Polynomial.map_sub, Polynomial.map_monomial, RingHom.map_one,
    Polynomial.monomial_one_right_eq_X_pow]
  congr 1
  change (Polynomial.mapRingHom (Int.castRingHom ℚ))
      (∑ i : Fin a.length, Polynomial.monomial (i : ℕ) (a.get i)) =
    ∑ i : Fin a.length, Polynomial.C (a.get i : ℚ) * Polynomial.X ^ (i : ℕ)
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change Polynomial.map (Int.castRingHom ℚ) (Polynomial.monomial (i : ℕ) (a.get i)) = _
  rw [Polynomial.map_monomial, ← Polynomial.C_mul_X_pow_eq_monomial]
  rfl

/-- Definitional unification of `listRecurrence` across the four integer LRS modules and
stock-Mathlib `LinearRecurrence.IsSolution` certification of all four flagship integer witnesses:
`Variant B` (`Order6ExactThreshold.aWit, initWit`), `Variant C` (`initVariantC`),
`Order-8` (`Order8MultiFrequencyPositivity.aWit8, initWit8`), and `aStableCounter`. -/
theorem flagship_witnesses_are_mathlib_linearRecurrence_solutions :
    (toMathlibLinearRecurrence Order6ExactThreshold.aWit).IsSolution
      (Order6ExactThreshold.listRecurrence
        Order6ExactThreshold.aWit Order6ExactThreshold.initWit) ∧
    (toMathlibLinearRecurrence Order6InhomogeneousThreshold.aWit).IsSolution
      (Order6InhomogeneousThreshold.listRecurrence
        Order6InhomogeneousThreshold.aWit Order6InhomogeneousThreshold.initVariantC) ∧
    (toMathlibLinearRecurrence Order8MultiFrequencyPositivity.aWit8).IsSolution
      (Order8MultiFrequencyPositivity.listRecurrence
        Order8MultiFrequencyPositivity.aWit8 Order8MultiFrequencyPositivity.initWit8) ∧
    (toMathlibLinearRecurrence aStableCounter).IsSolution
      (Order6PositivityBoundary.listRecurrence aStableCounter initStableCounter) := by
  have hEqB : Order6ExactThreshold.listRecurrence =
      Order6PositivityBoundary.listRecurrence := rfl
  have hEqC : Order6InhomogeneousThreshold.listRecurrence =
      Order6PositivityBoundary.listRecurrence := rfl
  have hEq8 : Order8MultiFrequencyPositivity.listRecurrence =
      Order6PositivityBoundary.listRecurrence := rfl
  refine ⟨?_, ?_, ?_, listRecurrence_isSolution_linearRecurrence (by decide)⟩
  · rw [hEqB]
    exact listRecurrence_isSolution_linearRecurrence (by decide)
  · rw [hEqC]
    exact listRecurrence_isSolution_linearRecurrence (by decide)
  · rw [hEq8]
    exact listRecurrence_isSolution_linearRecurrence (by decide)

/-- **Master Theorem 2 (`criticalPositivityMasterClassification`):**
Unified modular classification, sharpness, exact-reduction, multi-frequency, and cross-lab
Dirichlet GRH bridge capstone across critical and higher-order linear recurrence / exponential-sum
sequences:
1. **Strict Normalized Dominant Margin Soundness & `2^n + (-2)^n - 1` `IsStableClass` Sharpness;**
2. **Orbit-Closure Recurrent Negative Lead (Zero Rational-Independence Assumption) & Ambient-Torus
   Spurious Witness;**
3. **Baker-Free `|B| > π * A` Positivity Failure Under Geometric Subdominant Tails (`0 ≤ r < R`);**
4. **Two-Sided Subdominant-Tail Band Sandwich & Exact Curved `arctan` Two-Way Reductions for
   Homogeneous `Variant B` and Inhomogeneous `Variant C`;**
5. **Order-6 and Order-8 Non-Tameness (`¬ ClassesSatisfy IsTameClass`) Certified as Stock-Mathlib
   `LinearRecurrence ℤ` Solutions;**
6. **Order-8 Mixed-Degree Multi-Frequency Threshold Collapse to `0` & Order-10 Simultaneous
   `O(1 / n)` Quadratic Diophantine Shield;**
7. **Cross-Lab Primitive Dirichlet `CompletedLFunctionGRH` ↔ Li–Cayley Zero-Multiset
   `UltimatePositivity` Equivalence.** -/
theorem criticalPositivityMasterClassification :
    -- (1) Strict normalized margin soundness & IsStableClass subdominant counterexample
    ((∀ (u dom rem : ℕ → ℝ) (R δ : ℝ) (κ : ℕ),
        0 < R → 0 < δ →
        (∀ᶠ n : ℕ in Filter.atTop, u n = R ^ n * (n : ℝ) ^ κ * (dom n + rem n)) →
        (∀ᶠ n : ℕ in Filter.atTop, δ ≤ dom n) →
        Filter.Tendsto rem Filter.atTop (𝓝 0) →
        (∀ᶠ n : ℕ in Filter.atTop, 0 < u n) ∧ (∀ᶠ n : ℕ in Filter.atTop, 0 ≤ u n)) ∧
      (Order6PositivityBoundary.IsRecList aStableCounter initStableCounter ∧
        Order6PositivityBoundary.IsStableClass betaStableCounter polyStableCounter ∧
        (toMathlibLinearRecurrence aStableCounter).IsSolution
          (Order6PositivityBoundary.listRecurrence aStableCounter initStableCounter) ∧
        ¬ (∀ᶠ n : ℕ in Filter.atTop,
            0 ≤ Order6PositivityBoundary.listRecurrence aStableCounter initStableCounter n))) ∧
    -- (2) Orbit-closure recurrent negative lead (any unit-circle frequencies) & ambient-torus witness
    ((∀ (s : ℕ) (c z : Fin s → ℂ),
        (∀ i : Fin s, ‖z i‖ = 1) →
        (∃ m₀ : ℕ, (∑ i : Fin s, ((c i) * (z i) ^ m₀).re) < 0) →
        ∀ (u : ℕ → ℝ) (R : ℝ) (κ : ℕ) (rem : ℕ → ℝ),
          0 < R →
          Filter.Tendsto rem Filter.atTop (𝓝 0) →
          (∀ᶠ n : ℕ in Filter.atTop,
            u n = R ^ n * (n : ℝ) ^ κ * ((∑ i : Fin s, ((c i) * (z i) ^ n).re) + rem n)) →
          (∃ᶠ n : ℕ in Filter.atTop, u n < 0) ∧ ¬ (∀ᶠ n : ℕ in Filter.atTop, 0 ≤ u n)) ∧
      (ambientTorusTrigPoly Complex.I 1 < 0 ∧
        ∀ z : ℂ, ‖z‖ = 1 → ∀ n : ℕ, 0 < ambientTorusTrigPoly (z ^ n) ((z ^ 2) ^ n))) ∧
    -- (3) |B| > π * A geometric subdominant-tail obstruction
    (∀ (u E_raw : ℕ → ℝ) (R A B C α β : ℝ),
      0 < R → 0 < A → Real.pi * A < |B| → Irrational α →
      (∀ᶠ n : ℕ in Filter.atTop,
        u n = R ^ n *
          ((A * (n : ℝ) + C) * (1 - Real.cos (2 * Real.pi * ((n : ℝ) * α - β))) +
            B * Real.sin (2 * Real.pi * ((n : ℝ) * α - β))) + E_raw n) →
      (∃ M : ℝ, 0 ≤ M ∧ ∃ r : ℝ, 0 ≤ r ∧ r < R ∧
        ∀ᶠ n : ℕ in Filter.atTop, |E_raw n| ≤ M * r ^ n) →
      ¬ (∀ᶠ n : ℕ in Filter.atTop, 0 ≤ u n)) ∧
    -- (4) Critical tail-band sandwich & exact Variant B / Variant C curved-threshold reductions
    ((∀ (u H η E_raw : ℕ → ℝ) (R : ℝ),
        0 < R → (∀ n : ℕ, 0 ≤ η n) →
        (∀ᶠ n : ℕ in Filter.atTop, u n = R ^ n * H n + E_raw n) →
        (∀ᶠ n : ℕ in Filter.atTop, |E_raw n| ≤ R ^ n * η n) →
        (AmbiguityBandSet H η).Finite →
        ((∀ᶠ n : ℕ in Filter.atTop, 0 ≤ u n) ↔ (InnerDefiniteNegSet H η).Finite) ∧
        ((∀ᶠ n : ℕ in Filter.atTop, 0 ≤ u n) ↔ {n : ℕ | H n < 0}.Finite)) ∧
      ((∀ᶠ n : ℕ in Filter.atTop,
          0 ≤ Order6ExactThreshold.listRecurrence
            Order6ExactThreshold.aWit Order6ExactThreshold.initWit n) ↔
        Order6ExactThreshold.CoprimeExceedanceSet.Finite) ∧
      ((∀ᶠ n : ℕ in Filter.atTop,
          0 ≤ Order6InhomogeneousThreshold.listRecurrence
            Order6InhomogeneousThreshold.aWit Order6InhomogeneousThreshold.initVariantC n) ↔
        (Order6InhomogeneousThreshold.InhomExceedanceSet
          25 1 25 Order6InhomogeneousThreshold.alphaRot
          Order6InhomogeneousThreshold.beta0).Finite)) ∧
    -- (5) Order-6 & Order-8 ¬ ClassesSatisfy IsTameClass + stock-Mathlib LinearRecurrence ℤ bridge
    ((∃ a init : List ℤ,
        Order6PositivityBoundary.IsRecList a init ∧
        a.length = 6 ∧
        (toMathlibLinearRecurrence a).IsSolution
          (Order6PositivityBoundary.listRecurrence a init) ∧
        ¬ Order6PositivityBoundary.ClassesSatisfy
          (fun _ β Q => Order6PositivityBoundary.IsTameClass β Q)
          a.length (Order6PositivityBoundary.listRecurrence a init)) ∧
      (∃ a init : List ℤ,
        Order8MultiFrequencyPositivity.IsRecList a init ∧
        a.length = 8 ∧
        (toMathlibLinearRecurrence a).IsSolution
          (Order8MultiFrequencyPositivity.listRecurrence a init) ∧
        ¬ Order8MultiFrequencyPositivity.ClassesSatisfy
          (fun _ β Q => Order8MultiFrequencyPositivity.IsTameClass β Q)
          a.length (Order8MultiFrequencyPositivity.listRecurrence a init))) ∧
    -- (6) Order-8 mixed-degree collapse to 0 & Order-10 simultaneous O(1/n) Diophantine shield
    ((∀ A B₂ : ℤ, 1 ≤ A → B₂ ≠ 0 →
        ¬ (∀ᶠ n : ℕ in Filter.atTop,
            (0 : ℤ) ≤ A * (n : ℤ) * ((65 : ℤ) ^ n - (Order8MultiFrequencyPositivity.g1Pow n).1) +
              B₂ * (Order8MultiFrequencyPositivity.g2Pow n).2)) ∧
      (∀ R A₁ B₁ C₁ α₁ β₁ A₂ B₂ C₂ α₂ β₂ : ℝ,
        0 < R → 0 < A₁ → 0 < A₂ →
        (∀ᶠ n : ℕ in Filter.atTop,
          (∀ m₁ : ℤ,
            (|B₁| + Real.sqrt (B₁ ^ 2 + 4 * B₂ ^ 2 * (A₁ / A₂))) / (2 * A₁ * (n : ℝ)) <
              |((n : ℝ) * α₁ - β₁) - (m₁ : ℝ)|) ∨
          (∀ m₂ : ℤ,
            (|B₂| + Real.sqrt (B₂ ^ 2 + 4 * B₁ ^ 2 * (A₂ / A₁))) / (2 * A₂ * (n : ℝ)) <
              |((n : ℝ) * α₂ - β₂) - (m₂ : ℝ)|)) →
        ∀ᶠ n : ℕ in Filter.atTop,
          0 ≤ Order8MultiFrequencyPositivity.order10CritSeq
            R A₁ B₁ C₁ α₁ β₁ A₂ B₂ C₂ α₂ β₂ n)) ∧
    -- (7) Cross-lab Dirichlet GRH ↔ Li–Cayley zero-multiset UltimatePositivity equivalence
    (LiCayleyGrhPositivityBridge.CompletedLFunctionGRH ↔
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
        χ.IsPrimitive → ∀ Z : Multiset ℂ,
          LiCayleyGrhPositivityBridge.IsPrimitiveLZeroMultiset χ Z →
          ∀ᶠ n : ℕ in Filter.atTop, 0 ≤ LiCayleyGrhPositivityBridge.liSeq Z n) := by
  obtain ⟨hRecSt, _, _, _, _, _, hStClass, _, hNotEvSt⟩ :=
    nonnegDominantPart_not_sufficient_counterexample
  obtain ⟨_, _, _, hSolSt⟩ := flagship_witnesses_are_mathlib_linearRecurrence_solutions
  obtain ⟨_, _, _, hAmbNeg, hOrbPos⟩ := ambientTorus_spurious_negative_counterexample
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_,
    LiCayleyGrhPositivityBridge.completedLFunctionGRH_iff_multiset_ultimatePositivity.2.2⟩
  · -- Arm (1)
    exact ⟨fun _ _ _ _ _ _ hR hδ hD hM hRem =>
        strictNormalizedMargin_implies_ultimatePositivity hR hδ hD hM hRem,
      ⟨hRecSt, hStClass, hSolSt, hNotEvSt⟩⟩
  · -- Arm (2)
    refine ⟨?_, ⟨hAmbNeg, fun z hz n => (hOrbPos z hz).2 n |>.2⟩⟩
    intro s c z hz hNeg u R κ rem hR hRem hDecomp
    obtain ⟨_η, _hη, _hFreqF, hApply⟩ :=
      singleNegativeLead_implies_frequently_neg_and_not_ultimatePositivity c z hz hNeg
    exact hApply u R κ rem hR hRem hDecomp
  · -- Arm (3)
    intro u E_raw R A B C α β hR hA hBA hα hDecomp hGeom
    exact (not_eventually_nonneg_of_gt_pi_mul_with_geometric_tail
      hR hA hBA hα hDecomp hGeom).2
  · -- Arm (4)
    exact ⟨fun _ _ _ _ _ hR hη hD hT hAmb =>
        critical_tail_band_iff_of_finite_ambiguity hR hη hD hT hAmb,
      Order6ExactThreshold.ultimatePositivity_iff_coprime_exceedance_finite,
      Order6InhomogeneousThreshold.variantC_ultimatePositivity_iff_exceedance_finite⟩
  · -- Arm (5)
    constructor
    · obtain ⟨a, init, hRec, hLen, hNotCS⟩ :=
        Order6PositivityBoundary.exists_order6_recList_not_classesSatisfy_isTameClass
      exact ⟨a, init, hRec, hLen, listRecurrence_isSolution_linearRecurrence hRec.1, hNotCS⟩
    · obtain ⟨a, init, hRec, hLen, hNotCS⟩ :=
        Order8MultiFrequencyPositivity.exists_order8_recList_not_classesSatisfy_isTameClass
      have hEq8 : Order8MultiFrequencyPositivity.listRecurrence =
          Order6PositivityBoundary.listRecurrence := rfl
      refine ⟨a, init, hRec, hLen, ?_, hNotCS⟩
      rw [hEq8]
      exact listRecurrence_isSolution_linearRecurrence hRec.1
  · -- Arm (6)
    exact ⟨fun _ _ hA hB₂ =>
        Order8MultiFrequencyPositivity.order8_hypotenuse65_mixed_not_eventually_nonneg hA hB₂,
      fun _ _ _ _ _ _ _ _ _ _ _ hR hA₁ hA₂ hSh =>
        Order8MultiFrequencyPositivity.order10_eventually_nonneg_of_simultaneous_lower_bound
          hR hA₁ hA₂ hSh⟩

end

/-! ## 6. Compile-Time Transitive Axiom Verification -/

section AxiomAudit

open Lean Elab Command

run_cmd do
  let targets : List Name := [
    ``CriticalPositivityMaster.strictNormalizedMargin_implies_ultimatePositivity,
    ``CriticalPositivityMaster.strictNormalizedMargin_rawRemainder_implies_ultimatePositivity,
    ``CriticalPositivityMaster.listRecurrence_aStableCounter_eq,
    ``CriticalPositivityMaster.isRecList_aStableCounter,
    ``CriticalPositivityMaster.nonnegDominantPart_not_sufficient_counterexample,
    ``CriticalPositivityMaster.unitCircle_simultaneous_return_times,
    ``CriticalPositivityMaster.singleNegativeLead_implies_frequently_neg_and_not_ultimatePositivity,
    ``CriticalPositivityMaster.ambientTorus_spurious_negative_counterexample,
    ``CriticalPositivityMaster.geometric_subdominant_tail_rescaled_tendsto_zero,
    ``CriticalPositivityMaster.not_eventually_nonneg_of_gt_pi_mul_with_geometric_tail,
    ``CriticalPositivityMaster.critical_tail_band_sandwich,
    ``CriticalPositivityMaster.critical_tail_band_iff_of_finite_ambiguity,
    ``CriticalPositivityMaster.critical_zero_tail_specialization,
    ``CriticalPositivityMaster.listRecurrence_isSolution_linearRecurrence,
    ``CriticalPositivityMaster.listRecurrence_eq_mkSol,
    ``CriticalPositivityMaster.toMathlibLinearRecurrence_charPoly_map_rat,
    ``CriticalPositivityMaster.flagship_witnesses_are_mathlib_linearRecurrence_solutions,
    ``CriticalPositivityMaster.criticalPositivityMasterClassification
  ]
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for thm in targets do
    let used ← collectAxioms thm
    for ax in used do
      if ax ∉ allowed then
        throwError m!"Disallowed foundational dependency in {thm}: {ax}"

#print axioms CriticalPositivityMaster.strictNormalizedMargin_implies_ultimatePositivity
#print axioms CriticalPositivityMaster.nonnegDominantPart_not_sufficient_counterexample
#print axioms CriticalPositivityMaster.unitCircle_simultaneous_return_times
#print axioms CriticalPositivityMaster.singleNegativeLead_implies_frequently_neg_and_not_ultimatePositivity
#print axioms CriticalPositivityMaster.ambientTorus_spurious_negative_counterexample
#print axioms CriticalPositivityMaster.not_eventually_nonneg_of_gt_pi_mul_with_geometric_tail
#print axioms CriticalPositivityMaster.critical_tail_band_sandwich
#print axioms CriticalPositivityMaster.critical_tail_band_iff_of_finite_ambiguity
#print axioms CriticalPositivityMaster.critical_zero_tail_specialization
#print axioms CriticalPositivityMaster.listRecurrence_isSolution_linearRecurrence
#print axioms CriticalPositivityMaster.criticalPositivityMasterClassification

end AxiomAudit

end CriticalPositivityMaster
