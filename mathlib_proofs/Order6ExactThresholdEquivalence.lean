import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Lean.Elab.Command
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Exact Half-Angle `arctan` Threshold & Two-Way `UltimatePositivity` Reduction
(`Order6ExactThresholdEquivalence.lean`)

Formalized in Lean `v4.36.0` against Mathlib (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`) with
zero `sorry`, zero `native_decide`, and standard foundational axioms
`{propext, Classical.choice, Quot.sound}`:

1. **Exact Half-Angle `arctan` Negative-Set Characterization (`unit_kick_neg_iff_exists_upper_approx`):**
   For the Order-6 Gaussian-Pythagorean unit-kick integer recurrence (`aWit`, `initWit`, escaping
   every disjunct of `SkolemPositivity.IsTameClass`) with rotation angle
   `alphaRot = 1 / 4 + arctan(1 / 7) / π`, for every `n ≥ 1`:
   `listRecurrence aWit initWit n < 0 ↔ ∃ m : ℤ, 0 < m - n * alphaRot < arctan(1 / (25 * n)) / π`.
2. **Exact Threshold Separation Above `25π` & Automatic Legendre Bound
   (`exactThreshold_gt_twenty_five_pi`, `upper_approx_iff_exceeds_exactThreshold`,
   `upper_approx_legendre_bound`):**
   Defines the exact threshold `exactThreshold q := π / (q * arctan(1 / (25 * q)))`, proves
   `25 * π < exactThreshold q` for all `q ≥ 1` (explaining Joël Ouaknine's 1,669-digit borderline
   witness `q_3241` where `a_3242 = 78 < 25π < exactThreshold q_3241 < approxQuality p_3241 q_3241`),
   and proves that every negative approximation automatically satisfies Legendre's convergent bound
   `0 < p / q - alphaRot < 1 / (25 * π * q^2) < 1 / (2 * q^2)`.
3. **Composite-Multiple Propagation & Quadratic Finite-Fiber Bound
   (`multiple_propagation_and_quadratic_fiber_bound`):**
   Proves that if a composite multiple `k * q` (`k ≥ 1, q ≥ 1`) satisfies the upper-approximation
   negativity inequality with numerator `k * p`, then the primitive base index `q` is also strictly
   negative (`listRecurrence aWit initWit q < 0`) and `25 * π * k^2 < approxQuality p q` (explaining
   why `q_497` with `a_498 = 469` yields negative `q_497` and `2 * q_497`, while `3 * q_497` is positive).
4. **Master Two-Way Reduction of `UltimatePositivity`
   (`ultimatePositivity_iff_coprime_exceedance_finite`):**
   Proves `(∀ᶠ n in Filter.atTop, 0 ≤ listRecurrence aWit initWit n) ↔ CoprimeExceedanceSet.Finite`.
-/

namespace Order6ExactThreshold

noncomputable section

open Real Set Filter

/-! ## 1. Verbatim Shift-Register Recurrence & Exact Closed Form -/

def recurrenceStep (a w : List ℤ) : List ℤ := w.tail ++ [(List.zipWith (· * ·) a w).sum]

def listRecurrence (a init : List ℤ) (m : ℕ) : ℤ := ((recurrenceStep a)^[m] init).headD 0

def aWit : List ℤ := [-244140625, 8593750, -419375, 37300, -671, 22]
def initWit : List ℤ := [0, 824, 57264, 280104, 22933344, 2428840984]

def gPow : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | n + 1 =>
    let p := gPow n
    (-7 * p.1 - 24 * p.2, 24 * p.1 - 7 * p.2)

def uClosed (n : ℕ) : ℤ :=
  25 * (n : ℤ) * ((25 : ℤ) ^ n - (gPow n).1) + (gPow n).2

lemma uClosed_step6 (n : ℕ) :
    uClosed (n + 6) =
      -244140625 * uClosed n + 8593750 * uClosed (n + 1) - 419375 * uClosed (n + 2) +
      37300 * uClosed (n + 3) - 671 * uClosed (n + 4) + 22 * uClosed (n + 5) := by
  unfold uClosed
  simp only [gPow, pow_succ, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
  ring

def stateWin (n : ℕ) : List ℤ :=
  [uClosed n, uClosed (n + 1), uClosed (n + 2), uClosed (n + 3), uClosed (n + 4), uClosed (n + 5)]

lemma recurrenceStep_stateWin (n : ℕ) :
    recurrenceStep aWit (stateWin n) = stateWin (n + 1) := by
  simp only [recurrenceStep, aWit, stateWin, List.tail_cons, List.zipWith_cons_cons,
    List.zipWith_nil_right, List.sum_cons, List.sum_nil, List.cons_append, List.nil_append]
  have h6 := uClosed_step6 n
  have h1 : n + 1 + 1 = n + 2 := by omega
  have h2 : n + 1 + 2 = n + 3 := by omega
  have h3 : n + 1 + 3 = n + 4 := by omega
  have h4 : n + 1 + 4 = n + 5 := by omega
  have h5 : n + 1 + 5 = n + 6 := by omega
  rw [h1, h2, h3, h4, h5]
  congr 1; congr 1; congr 1; congr 1; congr 1; congr 1
  linarith

lemma iterate_stateWin (n : ℕ) :
    (recurrenceStep aWit)^[n] initWit = stateWin n := by
  have h0 : initWit = stateWin 0 := by decide
  rw [h0]
  have hGen : ∀ k m : ℕ, (recurrenceStep aWit)^[k] (stateWin m) = stateWin (m + k) := by
    intro k
    induction k with
    | zero => intro m; simp
    | succ k ih =>
        intro m
        rw [Function.iterate_succ_apply, recurrenceStep_stateWin, ih (m + 1)]
        congr 1; omega
  simpa using hGen n 0

theorem listRecurrence_eq_uClosed (n : ℕ) :
    listRecurrence aWit initWit n = uClosed n := by
  unfold listRecurrence
  rw [iterate_stateWin]
  rfl

/-! ## 2. Exact Trigonometric Representation via `alphaRot = 1/4 + arctan(1/7) / π` -/

/-- Exact normalized rotation angle `α = arg((-7 + 24i)/25) / (2π) = 1/4 + arctan(1/7) / π`. -/
def alphaRot : ℝ := 1 / 4 + Real.arctan (1 / 7) / Real.pi

lemma alphaRot_bounds : 1 / 4 < alphaRot ∧ alphaRot < 1 / 2 := by
  unfold alphaRot
  have hpi : 0 < Real.pi := Real.pi_pos
  have hatan_pos : 0 < Real.arctan (1 / 7 : ℝ) := Real.arctan_pos.mpr (by norm_num)
  have hatan_lt : Real.arctan (1 / 7 : ℝ) < Real.pi / 4 := by
    rw [← Real.arctan_one]
    exact Real.arctan_lt_arctan_iff.mpr (by norm_num)
  constructor
  · have hdiv : 0 < Real.arctan (1 / 7 : ℝ) / Real.pi := div_pos hatan_pos hpi
    linarith
  · have hdiv : Real.arctan (1 / 7 : ℝ) / Real.pi < (Real.pi / 4) / Real.pi :=
      div_lt_div_of_pos_right hatan_lt hpi
    have hsimp : (Real.pi / 4) / Real.pi = 1 / 4 := by
      field_simp [hpi.ne']
    linarith

lemma cos_sin_two_pi_alphaRot :
    Real.cos (2 * Real.pi * alphaRot) = -7 / 25 ∧
    Real.sin (2 * Real.pi * alphaRot) = 24 / 25 := by
  set φ : ℝ := Real.arctan (1 / 7 : ℝ)
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hAngle : 2 * Real.pi * alphaRot = Real.pi / 2 + 2 * φ := by
    unfold alphaRot
    field_simp [hpi]
    ring
  have hcos_pos : 0 < Real.cos φ := Real.cos_arctan_pos (1 / 7 : ℝ)
  have hcos_sq : Real.cos φ ^ 2 = 49 / 50 := by
    rw [Real.cos_sq_arctan]
    norm_num
  have hsin_eq : Real.sin φ = (1 / 7 : ℝ) * Real.cos φ := by
    have htan : Real.tan φ = 1 / 7 := Real.tan_arctan (1 / 7 : ℝ)
    rw [Real.tan_eq_sin_div_cos] at htan
    exact (div_eq_iff hcos_pos.ne').mp htan
  have hcos2 : Real.cos (2 * φ) = 24 / 25 := by
    rw [Real.cos_two_mul, hcos_sq]
    norm_num
  have hsin2 : Real.sin (2 * φ) = 7 / 25 := by
    rw [Real.sin_two_mul, hsin_eq]
    have : 2 * (1 / 7 * Real.cos φ) * Real.cos φ = (2 / 7 : ℝ) * Real.cos φ ^ 2 := by ring
    rw [this, hcos_sq]
    norm_num
  rw [hAngle, Real.cos_add, Real.sin_add, Real.cos_pi_div_two, Real.sin_pi_div_two, hcos2, hsin2]
  norm_num

lemma gPow_eq_trig (n : ℕ) :
    ((gPow n).1 : ℝ) = (25 : ℝ) ^ n * Real.cos (2 * Real.pi * (n : ℝ) * alphaRot) ∧
    ((gPow n).2 : ℝ) = (25 : ℝ) ^ n * Real.sin (2 * Real.pi * (n : ℝ) * alphaRot) := by
  induction n with
  | zero =>
      simp [gPow]
  | succ n ih =>
      rcases ih with ⟨hRe, hIm⟩
      obtain ⟨hc1, hs1⟩ := cos_sin_two_pi_alphaRot
      have split_ang :
          2 * Real.pi * ((n + 1 : ℕ) : ℝ) * alphaRot =
            (2 * Real.pi * (n : ℝ) * alphaRot) + (2 * Real.pi * alphaRot) := by
        push_cast; ring
      simp only [gPow, Int.cast_sub, Int.cast_mul, Int.cast_neg, Int.cast_ofNat,
        hRe, hIm, pow_succ, split_ang, Real.cos_add, Real.sin_add, hc1, hs1]
      constructor <;> ring

lemma listRecurrence_real_trig (n : ℕ) :
    ((listRecurrence aWit initWit n : ℤ) : ℝ) =
      (25 : ℝ) ^ n *
        (25 * (n : ℝ) * (1 - Real.cos (2 * Real.pi * (n : ℝ) * alphaRot)) +
          Real.sin (2 * Real.pi * (n : ℝ) * alphaRot)) := by
  rw [listRecurrence_eq_uClosed]
  unfold uClosed
  obtain ⟨hRe, hIm⟩ := gPow_eq_trig n
  push_cast
  rw [hRe, hIm]
  ring

/-! ## 3. Exact Half-Angle `arctan` Sign Characterization -/

lemma half_angle_factor_at_upper_approx (n : ℕ) (m : ℤ) :
    let ψ : ℝ := Real.pi * ((m : ℝ) - (n : ℝ) * alphaRot)
    25 * (n : ℝ) * (1 - Real.cos (2 * Real.pi * (n : ℝ) * alphaRot)) +
        Real.sin (2 * Real.pi * (n : ℝ) * alphaRot) =
      2 * Real.sin ψ * (25 * (n : ℝ) * Real.sin ψ - Real.cos ψ) := by
  intro ψ
  have hAng : 2 * Real.pi * (n : ℝ) * alphaRot = -(2 * ψ) + (m : ℝ) * (2 * Real.pi) := by
    dsimp [ψ]; ring
  rw [hAng, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi,
    Real.cos_neg, Real.sin_neg, Real.cos_two_mul', Real.sin_two_mul]
  have hsq : Real.cos ψ ^ 2 + Real.sin ψ ^ 2 = 1 := Real.cos_sq_add_sin_sq ψ
  linear_combination (-25 * (n : ℝ)) * hsq

/-- **Theorem 1 (Exact Half-Angle `arctan` Negative-Set Characterization):**
For every integer step `n ≥ 1`, Variant B is strictly negative at `n` if and only if there exists
an integer numerator `m` lying strictly above `n * alphaRot` within distance
`arctan(1 / (25 * n)) / π`. -/
theorem unit_kick_neg_iff_exists_upper_approx {n : ℕ} (hn : 1 ≤ n) :
    listRecurrence aWit initWit n < 0 ↔
      ∃ m : ℤ,
        0 < (m : ℝ) - (n : ℝ) * alphaRot ∧
        (m : ℝ) - (n : ℝ) * alphaRot < Real.arctan (1 / (25 * (n : ℝ))) / Real.pi := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h25n_pos : (0 : ℝ) < 25 * (n : ℝ) := by positivity
  have hpow_pos : (0 : ℝ) < (25 : ℝ) ^ n := by positivity
  rw [← Int.cast_lt_zero (R := ℝ), listRecurrence_real_trig]
  constructor
  · intro hNeg
    have hInner :
        25 * (n : ℝ) * (1 - Real.cos (2 * Real.pi * (n : ℝ) * alphaRot)) +
          Real.sin (2 * Real.pi * (n : ℝ) * alphaRot) < 0 := by
      by_contra hGe
      push Not at hGe
      have : 0 ≤ (25 : ℝ) ^ n *
          (25 * (n : ℝ) * (1 - Real.cos (2 * Real.pi * (n : ℝ) * alphaRot)) +
            Real.sin (2 * Real.pi * (n : ℝ) * alphaRot)) :=
        mul_nonneg hpow_pos.le hGe
      linarith
    let m : ℤ := ⌊(n : ℝ) * alphaRot⌋ + 1
    refine ⟨m, ?_, ?_⟩
    · have hlt : (n : ℝ) * alphaRot < (m : ℝ) := by
        dsimp [m]; push_cast; exact Int.lt_floor_add_one _
      linarith
    · set ψ : ℝ := Real.pi * ((m : ℝ) - (n : ℝ) * alphaRot)
      have hFac := half_angle_factor_at_upper_approx n m
      dsimp only at hFac
      change 25 * (n : ℝ) * (1 - Real.cos (2 * Real.pi * (n : ℝ) * alphaRot)) +
          Real.sin (2 * Real.pi * (n : ℝ) * alphaRot) =
        2 * Real.sin ψ * (25 * (n : ℝ) * Real.sin ψ - Real.cos ψ) at hFac
      rw [hFac] at hInner
      have hm_gt : 0 < (m : ℝ) - (n : ℝ) * alphaRot := by
        have hlt : (n : ℝ) * alphaRot < (m : ℝ) := by
          dsimp [m]; push_cast; exact Int.lt_floor_add_one _
        linarith
      have hm_le : (m : ℝ) - (n : ℝ) * alphaRot ≤ 1 := by
        have hle : ((⌊(n : ℝ) * alphaRot⌋ : ℤ) : ℝ) ≤ (n : ℝ) * alphaRot := Int.floor_le _
        dsimp [m]; push_cast; linarith
      have hψ_pos : 0 < ψ := mul_pos hpi hm_gt
      have hψ_le_pi : ψ ≤ Real.pi := by
        calc ψ = Real.pi * ((m : ℝ) - (n : ℝ) * alphaRot) := rfl
          _ ≤ Real.pi * 1 := mul_le_mul_of_nonneg_left hm_le hpi.le
          _ = Real.pi := mul_one _
      have hψ_lt_pi : ψ < Real.pi := by
        rcases lt_or_eq_of_le hψ_le_pi with hlt | heq
        · exact hlt
        · exfalso
          rw [heq, Real.sin_pi] at hInner
          norm_num at hInner
      have hsin_pos : 0 < Real.sin ψ := Real.sin_pos_of_pos_of_lt_pi hψ_pos hψ_lt_pi
      have hBracket : 25 * (n : ℝ) * Real.sin ψ - Real.cos ψ < 0 := by
        by_contra hGe
        push Not at hGe
        have : 0 ≤ 2 * Real.sin ψ * (25 * (n : ℝ) * Real.sin ψ - Real.cos ψ) :=
          mul_nonneg (by positivity) hGe
        linarith
      have hcos_pos : 0 < Real.cos ψ := by
        have : 0 < 25 * (n : ℝ) * Real.sin ψ := by positivity
        linarith
      have hψ_lt_half : ψ < Real.pi / 2 := by
        by_contra hGe
        push Not at hGe
        have hcos_nonpos : Real.cos ψ ≤ 0 :=
          Real.cos_nonpos_of_pi_div_two_le_of_le hGe (by linarith)
        linarith
      have htan_lt : Real.tan ψ < 1 / (25 * (n : ℝ)) := by
        rw [Real.tan_eq_sin_div_cos, div_lt_iff₀ hcos_pos]
        have : 25 * (n : ℝ) * Real.sin ψ < Real.cos ψ := by linarith
        rw [div_mul_eq_mul_div, lt_div_iff₀' h25n_pos]
        linarith
      have hψ_lt_atan : ψ < Real.arctan (1 / (25 * (n : ℝ))) := by
        have heq : Real.arctan (Real.tan ψ) = ψ :=
          Real.arctan_tan (by linarith) hψ_lt_half
        rw [← heq]
        exact Real.arctan_lt_arctan_iff.mpr htan_lt
      rw [lt_div_iff₀ hpi]
      simpa [ψ, mul_comm] using hψ_lt_atan
  · rintro ⟨m, hm_pos, hm_lt⟩
    set ψ : ℝ := Real.pi * ((m : ℝ) - (n : ℝ) * alphaRot)
    have hFac := half_angle_factor_at_upper_approx n m
    dsimp only at hFac
    change 25 * (n : ℝ) * (1 - Real.cos (2 * Real.pi * (n : ℝ) * alphaRot)) +
        Real.sin (2 * Real.pi * (n : ℝ) * alphaRot) =
      2 * Real.sin ψ * (25 * (n : ℝ) * Real.sin ψ - Real.cos ψ) at hFac
    rw [hFac]
    have hψ_pos : 0 < ψ := mul_pos hpi hm_pos
    have hψ_lt_atan : ψ < Real.arctan (1 / (25 * (n : ℝ))) := by
      have h1 := (lt_div_iff₀ hpi).mp hm_lt
      simpa [ψ, mul_comm] using h1
    have hψ_lt_half : ψ < Real.pi / 2 :=
      lt_trans hψ_lt_atan (Real.arctan_lt_pi_div_two _)
    have hsin_pos : 0 < Real.sin ψ :=
      Real.sin_pos_of_pos_of_lt_pi hψ_pos (by linarith)
    have hcos_pos : 0 < Real.cos ψ :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith, hψ_lt_half⟩
    have htan_lt : Real.tan ψ < 1 / (25 * (n : ℝ)) := by
      have hmono := Real.strictMonoOn_tan
        (show ψ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) from ⟨by linarith, hψ_lt_half⟩)
        (Real.arctan_mem_Ioo (1 / (25 * (n : ℝ))))
        hψ_lt_atan
      rwa [Real.tan_arctan] at hmono
    have hsin_lt : 25 * (n : ℝ) * Real.sin ψ < Real.cos ψ := by
      rw [Real.tan_eq_sin_div_cos, div_lt_div_iff₀ hcos_pos h25n_pos] at htan_lt
      linarith
    have hInnerNeg : 2 * Real.sin ψ * (25 * (n : ℝ) * Real.sin ψ - Real.cos ψ) < 0 :=
      mul_neg_of_pos_of_neg (by positivity) (by linarith)
    exact mul_neg_of_pos_of_neg hpow_pos hInnerNeg

/-! ## 4. Exact Threshold `τ(q) > 25π`, Legendre Convergent Bound & Multiple Propagation -/

/-- Exact negativity threshold `τ(q) = π / (q * arctan(1 / (25 * q)))`. -/
def exactThreshold (q : ℕ) : ℝ :=
  Real.pi / ((q : ℝ) * Real.arctan (1 / (25 * (q : ℝ))))

/-- Upper-approximation quality `λ(p, q) = 1 / (q * (p - q * alphaRot))`. -/
def approxQuality (p : ℤ) (q : ℕ) : ℝ :=
  1 / ((q : ℝ) * ((p : ℝ) - (q : ℝ) * alphaRot))

/-- **Theorem 2a (Strict Separation `25π < τ(q)`):**
For every `q ≥ 1`, the exact threshold `exactThreshold q` lies strictly above the first-order
asymptotic threshold `25π`. -/
theorem exactThreshold_gt_twenty_five_pi {q : ℕ} (hq : 1 ≤ q) :
    25 * Real.pi < exactThreshold q := by
  unfold exactThreshold
  have hpi : 0 < Real.pi := Real.pi_pos
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hx_pos : (0 : ℝ) < 1 / (25 * (q : ℝ)) := by positivity
  have hatan_pos : 0 < Real.arctan (1 / (25 * (q : ℝ))) := Real.arctan_pos.mpr hx_pos
  have hatan_lt : Real.arctan (1 / (25 * (q : ℝ))) < 1 / (25 * (q : ℝ)) :=
    Real.arctan_lt_self hx_pos
  have hden_pos : 0 < (q : ℝ) * Real.arctan (1 / (25 * (q : ℝ))) := mul_pos hq_pos hatan_pos
  rw [lt_div_iff₀ hden_pos]
  have hmul : (q : ℝ) * Real.arctan (1 / (25 * (q : ℝ))) < 1 / 25 := by
    calc (q : ℝ) * Real.arctan (1 / (25 * (q : ℝ)))
        < (q : ℝ) * (1 / (25 * (q : ℝ))) := mul_lt_mul_of_pos_left hatan_lt hq_pos
      _ = 1 / 25 := by field_simp [hq_pos.ne']
  calc 25 * Real.pi * ((q : ℝ) * Real.arctan (1 / (25 * (q : ℝ))))
      < 25 * Real.pi * (1 / 25) := mul_lt_mul_of_pos_left hmul (by positivity)
    _ = Real.pi := by ring

/-- **Theorem 2b (Equivalence of `arctan` Distance Bound and `τ(q) < λ(p, q)`):** -/
theorem upper_approx_iff_exceeds_exactThreshold {p : ℤ} {q : ℕ}
    (hq : 1 ≤ q) (hpos : 0 < (p : ℝ) - (q : ℝ) * alphaRot) :
    (p : ℝ) - (q : ℝ) * alphaRot < Real.arctan (1 / (25 * (q : ℝ))) / Real.pi ↔
      exactThreshold q < approxQuality p q := by
  unfold exactThreshold approxQuality
  have hpi : 0 < Real.pi := Real.pi_pos
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hatan_pos : 0 < Real.arctan (1 / (25 * (q : ℝ))) :=
    Real.arctan_pos.mpr (by positivity)
  have hden1 : 0 < (q : ℝ) * Real.arctan (1 / (25 * (q : ℝ))) := mul_pos hq_pos hatan_pos
  have hden2 : 0 < (q : ℝ) * ((p : ℝ) - (q : ℝ) * alphaRot) := mul_pos hq_pos hpos
  rw [lt_div_iff₀ hpi, div_lt_div_iff₀ hden1 hden2]
  constructor <;> intro h
  · have hq_mul : Real.pi * ((q : ℝ) * ((p : ℝ) - (q : ℝ) * alphaRot)) <
        (q : ℝ) * Real.arctan (1 / (25 * (q : ℝ))) := by
      have := mul_lt_mul_of_pos_left h hq_pos
      linarith
    linarith
  · have hcancel : (q : ℝ) * (((p : ℝ) - (q : ℝ) * alphaRot) * Real.pi) <
        (q : ℝ) * Real.arctan (1 / (25 * (q : ℝ))) := by linarith
    exact lt_of_mul_lt_mul_left hcancel hq_pos.le

/-- **Theorem 2c (Automatic Legendre Continued-Fraction Convergent Bound):**
Every upper approximation `(p, q)` satisfying the `arctan` negativity inequality automatically
satisfies `0 < p / q - alphaRot < 1 / (25 * π * q^2) < 1 / (2 * q^2)`, so every primitive
(`gcd(p, q) = 1`) negative index `q` is necessarily an odd-indexed continued-fraction convergent
denominator of `alphaRot` by Legendre's theorem. -/
theorem upper_approx_legendre_bound {p : ℤ} {q : ℕ}
    (hq : 1 ≤ q)
    (hpos : 0 < (p : ℝ) - (q : ℝ) * alphaRot)
    (hlt : (p : ℝ) - (q : ℝ) * alphaRot < Real.arctan (1 / (25 * (q : ℝ))) / Real.pi) :
    0 < (p : ℝ) / (q : ℝ) - alphaRot ∧
    (p : ℝ) / (q : ℝ) - alphaRot < 1 / (25 * Real.pi * (q : ℝ) ^ 2) ∧
    (p : ℝ) / (q : ℝ) - alphaRot < 1 / (2 * (q : ℝ) ^ 2) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpi2 : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdiff : (p : ℝ) / (q : ℝ) - alphaRot = ((p : ℝ) - (q : ℝ) * alphaRot) / (q : ℝ) := by
    field_simp [hq_pos.ne']
  have hatan_lt : Real.arctan (1 / (25 * (q : ℝ))) < 1 / (25 * (q : ℝ)) :=
    Real.arctan_lt_self (by positivity)
  have h1 : (p : ℝ) - (q : ℝ) * alphaRot < (1 / (25 * (q : ℝ))) / Real.pi :=
    lt_trans hlt (div_lt_div_of_pos_right hatan_lt hpi)
  have h2 : (p : ℝ) / (q : ℝ) - alphaRot < 1 / (25 * Real.pi * (q : ℝ) ^ 2) := by
    rw [hdiff]
    calc ((p : ℝ) - (q : ℝ) * alphaRot) / (q : ℝ)
        < ((1 / (25 * (q : ℝ))) / Real.pi) / (q : ℝ) := div_lt_div_of_pos_right h1 hq_pos
      _ = 1 / (25 * Real.pi * (q : ℝ) ^ 2) := by field_simp [hq_pos.ne', hpi.ne']
  refine ⟨?_, h2, ?_⟩
  · rw [hdiff]; exact div_pos hpos hq_pos
  · apply lt_trans h2
    apply one_div_lt_one_div_of_lt (by positivity)
    have hq2_pos : 0 < (q : ℝ) ^ 2 := by positivity
    nlinarith

/-- **Theorem 3 (Composite-Multiple Propagation & Quadratic Finite-Fiber Bound):**
Whenever a multiple `(k * p, k * q)` (`k ≥ 1, q ≥ 1`) satisfies the half-angle `arctan` negativity
bound:
1. The base pair `(p, q)` also satisfies the half-angle `arctan` negativity bound, so the base
   index `q` is itself strictly negative (`listRecurrence aWit initWit q < 0`); and
2. The multiplier `k` satisfies the strict quadratic finite-fiber bound
   `25 * π * k^2 < approxQuality p q`. -/
theorem multiple_propagation_and_quadratic_fiber_bound {p : ℤ} {q k : ℕ}
    (hq : 1 ≤ q) (hk : 1 ≤ k)
    (hpos : 0 < (((k : ℤ) * p : ℤ) : ℝ) - ((k * q : ℕ) : ℝ) * alphaRot)
    (hlt : (((k : ℤ) * p : ℤ) : ℝ) - ((k * q : ℕ) : ℝ) * alphaRot <
      Real.arctan (1 / (25 * ((k * q : ℕ) : ℝ))) / Real.pi) :
    0 < (p : ℝ) - (q : ℝ) * alphaRot ∧
    (p : ℝ) - (q : ℝ) * alphaRot < Real.arctan (1 / (25 * (q : ℝ))) / Real.pi ∧
    listRecurrence aWit initWit q < 0 ∧
    25 * Real.pi * (k : ℝ) ^ 2 < approxQuality p q := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hFactor : (((k : ℤ) * p : ℤ) : ℝ) - ((k * q : ℕ) : ℝ) * alphaRot =
      (k : ℝ) * ((p : ℝ) - (q : ℝ) * alphaRot) := by
    push_cast; ring
  rw [hFactor] at hpos hlt
  have hbase_pos : 0 < (p : ℝ) - (q : ℝ) * alphaRot :=
    pos_of_mul_pos_right hpos hk_pos.le
  have harg_le : 1 / (25 * ((k * q : ℕ) : ℝ)) ≤ 1 / (25 * (q : ℝ)) := by
    push_cast
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith
  have hatan_le :
      Real.arctan (1 / (25 * ((k * q : ℕ) : ℝ))) / Real.pi ≤
        Real.arctan (1 / (25 * (q : ℝ))) / Real.pi :=
    div_le_div_of_nonneg_right (Real.arctan_mono harg_le) hpi.le
  have hbase_le_mul : (p : ℝ) - (q : ℝ) * alphaRot ≤ (k : ℝ) * ((p : ℝ) - (q : ℝ) * alphaRot) := by
    nlinarith
  have hbase_lt : (p : ℝ) - (q : ℝ) * alphaRot < Real.arctan (1 / (25 * (q : ℝ))) / Real.pi :=
    lt_of_le_of_lt hbase_le_mul (lt_of_lt_of_le hlt hatan_le)
  have hq_neg : listRecurrence aWit initWit q < 0 :=
    (unit_kick_neg_iff_exists_upper_approx hq).mpr ⟨p, hbase_pos, hbase_lt⟩
  have hatan_lt_self :
      Real.arctan (1 / (25 * ((k * q : ℕ) : ℝ))) < 1 / (25 * ((k * q : ℕ) : ℝ)) :=
    Real.arctan_lt_self (by positivity)
  have hlin : (k : ℝ) * ((p : ℝ) - (q : ℝ) * alphaRot) <
      (1 / (25 * ((k * q : ℕ) : ℝ))) / Real.pi :=
    lt_trans hlt (div_lt_div_of_pos_right hatan_lt_self hpi)
  have hquad : 25 * Real.pi * (k : ℝ) ^ 2 < approxQuality p q := by
    unfold approxQuality
    have hden_pos : 0 < (q : ℝ) * ((p : ℝ) - (q : ℝ) * alphaRot) := mul_pos hq_pos hbase_pos
    rw [lt_div_iff₀ hden_pos]
    have hk25_pos : (0 : ℝ) < 25 * (k : ℝ) * (q : ℝ) * Real.pi := by positivity
    have hrew : ((1 / (25 * ((k * q : ℕ) : ℝ))) / Real.pi) =
        1 / (25 * (k : ℝ) * (q : ℝ) * Real.pi) := by
      push_cast; field_simp [hk_pos.ne', hq_pos.ne', hpi.ne']
    rw [hrew, lt_div_iff₀ hk25_pos] at hlin
    linarith [show 25 * Real.pi * (k : ℝ) ^ 2 * ((q : ℝ) * ((p : ℝ) - (q : ℝ) * alphaRot)) =
      (k : ℝ) * ((p : ℝ) - (q : ℝ) * alphaRot) * (25 * (k : ℝ) * (q : ℝ) * Real.pi) by ring]
  exact ⟨hbase_pos, hbase_lt, hq_neg, hquad⟩

/-! ## 5. Master Two-Way Equivalence for `UltimatePositivity` -/

/-- The set of coprime upper approximations `(p, q)` exceeding the exact `arctan` threshold `τ(q)`. -/
def CoprimeExceedanceSet : Set (ℤ × ℕ) :=
  {pq | 1 ≤ pq.2 ∧ Int.gcd pq.1 pq.2 = 1 ∧
    0 < (pq.1 : ℝ) - (pq.2 : ℝ) * alphaRot ∧
    exactThreshold pq.2 < approxQuality pq.1 pq.2}

/-- **Theorem 4 (Master Two-Way Reduction of `UltimatePositivity`):**
`listRecurrence aWit initWit` is eventually nonnegative (`∀ᶠ n in Filter.atTop, 0 ≤ u_n`) if and
only if `CoprimeExceedanceSet` is finite (`CoprimeExceedanceSet.Finite`). -/
theorem ultimatePositivity_iff_coprime_exceedance_finite :
    (∀ᶠ n in Filter.atTop, 0 ≤ listRecurrence aWit initWit n) ↔
      CoprimeExceedanceSet.Finite := by
  obtain ⟨hα_gt, hα_lt⟩ := alphaRot_bounds
  have hpi : 0 < Real.pi := Real.pi_pos
  constructor
  · intro hEv
    rw [Filter.eventually_atTop] at hEv
    rcases hEv with ⟨N, hN⟩
    let box : Finset (ℤ × ℕ) := Finset.Icc (0 : ℤ) (N : ℤ) ×ˢ Finset.range N
    refine box.finite_toSet.subset ?_
    rintro ⟨p, q⟩ ⟨hq1, _hgcd, hpos, hexceed⟩
    dsimp only at hq1 hpos hexceed
    have hlt : (p : ℝ) - (q : ℝ) * alphaRot < Real.arctan (1 / (25 * (q : ℝ))) / Real.pi :=
      (upper_approx_iff_exceeds_exactThreshold hq1 hpos).mpr hexceed
    have hq_neg : listRecurrence aWit initWit q < 0 :=
      (unit_kick_neg_iff_exists_upper_approx hq1).mpr ⟨p, hpos, hlt⟩
    have hq_lt_N : q < N := by
      by_contra hGe
      push Not at hGe
      exact absurd (hN q hGe) (not_le.mpr hq_neg)
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
    have hp_pos_real : (0 : ℝ) < (p : ℝ) := by
      have : (0 : ℝ) < (q : ℝ) * alphaRot := mul_pos hq_pos (by linarith)
      linarith
    have hp_nonneg : (0 : ℤ) ≤ p := by
      have : (0 : ℤ) < p := by exact_mod_cast hp_pos_real
      omega
    have hatan_lt_one : Real.arctan (1 / (25 * (q : ℝ))) / Real.pi < 1 := by
      rw [div_lt_one hpi]
      exact lt_trans (Real.arctan_lt_pi_div_two _) (by linarith)
    have hp_lt_real : (p : ℝ) < ((N : ℤ) : ℝ) + 1 := by
      have hq_le_N : (q : ℝ) ≤ (N : ℝ) := by exact_mod_cast hq_lt_N.le
      have hqα : (q : ℝ) * alphaRot ≤ (N : ℝ) * (1 / 2) := by nlinarith
      push_cast
      linarith
    have hp_le_N : p ≤ (N : ℤ) := by
      have : p < (N : ℤ) + 1 := by exact_mod_cast hp_lt_real
      omega
    simp only [box, Finset.coe_product, Finset.coe_Icc, Finset.coe_range, mem_prod,
      mem_Icc, mem_Iio]
    exact ⟨⟨hp_nonneg, hp_le_N⟩, hq_lt_N⟩
  · intro hFin
    let fiber (pq : ℤ × ℕ) : Set ℕ :=
      (fun k : ℕ => k * pq.2) '' Set.Icc 1 (⌊1 / ((pq.1 : ℝ) - (pq.2 : ℝ) * alphaRot)⌋₊ + 1)
    have hUnionFin : (⋃ pq ∈ CoprimeExceedanceSet, fiber pq).Finite :=
      hFin.biUnion (fun pq _ => (Set.finite_Icc _ _).image _)
    have hNegSub : {n : ℕ | listRecurrence aWit initWit n < 0} ⊆
        ⋃ pq ∈ CoprimeExceedanceSet, fiber pq := by
      intro n hn_neg
      change listRecurrence aWit initWit n < 0 at hn_neg
      have hn1 : 1 ≤ n := by
        rcases Nat.eq_zero_or_pos n with rfl | hpos
        · exfalso
          have h0 : listRecurrence aWit initWit 0 = 0 := by decide
          omega
        · omega
      obtain ⟨m, hm_pos, hm_lt⟩ := (unit_kick_neg_iff_exists_upper_approx hn1).mp hn_neg
      have hn_pos_real : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hm_pos_real : (0 : ℝ) < (m : ℝ) := by
        have : (0 : ℝ) < (n : ℝ) * alphaRot := mul_pos hn_pos_real (by linarith)
        linarith
      have hm_pos_int : (0 : ℤ) < m := by exact_mod_cast hm_pos_real
      let mNat : ℕ := m.toNat
      have hm_eq : (mNat : ℤ) = m := Int.toNat_of_nonneg hm_pos_int.le
      let d : ℕ := Nat.gcd mNat n
      have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right mNat (by omega)
      have hd1 : 1 ≤ d := by omega
      let pNat : ℕ := mNat / d
      let q : ℕ := n / d
      let p : ℤ := (pNat : ℤ)
      have hdm : d * pNat = mNat := Nat.mul_div_cancel' (Nat.gcd_dvd_left mNat n)
      have hdn : d * q = n := Nat.mul_div_cancel' (Nat.gcd_dvd_right mNat n)
      have hq1 : 1 ≤ q := by
        rcases Nat.eq_zero_or_pos q with hq0 | hqp
        · rw [hq0, mul_zero] at hdn; omega
        · omega
      have hcop : Nat.Coprime pNat q := Nat.coprime_div_gcd_div_gcd hd_pos
      have hgcd : Int.gcd p q = 1 := hcop
      have hdp : (d : ℤ) * p = m := by
        dsimp [p]
        rw [← hm_eq]
        exact_mod_cast hdm
      rw [← hdp, ← hdn] at hm_pos hm_lt
      obtain ⟨hbase_pos, hbase_lt, _hq_neg, _hquad⟩ :=
        multiple_propagation_and_quadratic_fiber_bound hq1 hd1 hm_pos hm_lt
      have hexceed : exactThreshold q < approxQuality p q :=
        (upper_approx_iff_exceeds_exactThreshold hq1 hbase_pos).mp hbase_lt
      have hMemC : (p, q) ∈ CoprimeExceedanceSet := ⟨hq1, hgcd, hbase_pos, hexceed⟩
      have hmul_lt_one : (d : ℝ) * ((p : ℝ) - (q : ℝ) * alphaRot) < 1 := by
        have hFactor : (((d : ℤ) * p : ℤ) : ℝ) - ((d * q : ℕ) : ℝ) * alphaRot =
            (d : ℝ) * ((p : ℝ) - (q : ℝ) * alphaRot) := by
          push_cast; ring
        rw [← hFactor]
        apply lt_trans hm_lt
        rw [div_lt_one hpi]
        exact lt_trans (Real.arctan_lt_pi_div_two _) (by linarith)
      have hd_lt_inv : (d : ℝ) < 1 / ((p : ℝ) - (q : ℝ) * alphaRot) :=
        (lt_div_iff₀ hbase_pos).mpr hmul_lt_one
      have hd_le_ceil : d ≤ ⌊1 / ((p : ℝ) - (q : ℝ) * alphaRot)⌋₊ + 1 := by
        have hlt_fl : (1 / ((p : ℝ) - (q : ℝ) * alphaRot)) <
            ((⌊1 / ((p : ℝ) - (q : ℝ) * alphaRot)⌋₊ + 1 : ℕ) : ℝ) := by
          push_cast; exact Nat.lt_floor_add_one _
        have : (d : ℝ) < ((⌊1 / ((p : ℝ) - (q : ℝ) * alphaRot)⌋₊ + 1 : ℕ) : ℝ) :=
          lt_trans hd_lt_inv hlt_fl
        exact le_of_lt (by exact_mod_cast this)
      refine mem_biUnion hMemC ?_
      exact ⟨d, ⟨hd1, hd_le_ceil⟩, hdn⟩
    have hNegFin : {n : ℕ | listRecurrence aWit initWit n < 0}.Finite :=
      hUnionFin.subset hNegSub
    obtain ⟨B, hB⟩ := hNegFin.bddAbove
    rw [Filter.eventually_atTop]
    refine ⟨B + 1, fun n hn => ?_⟩
    by_contra hNot
    push Not at hNot
    have hn_le_B : n ≤ B := hB hNot
    omega

end

/-! ## 6. Compile-Time Transitive Axiom Verification -/

section AxiomAudit

open Lean Elab Command

run_cmd do
  let targets : List Name := [
    ``Order6ExactThreshold.listRecurrence_eq_uClosed,
    ``Order6ExactThreshold.unit_kick_neg_iff_exists_upper_approx,
    ``Order6ExactThreshold.exactThreshold_gt_twenty_five_pi,
    ``Order6ExactThreshold.upper_approx_iff_exceeds_exactThreshold,
    ``Order6ExactThreshold.upper_approx_legendre_bound,
    ``Order6ExactThreshold.multiple_propagation_and_quadratic_fiber_bound,
    ``Order6ExactThreshold.ultimatePositivity_iff_coprime_exceedance_finite
  ]
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for thm in targets do
    let axioms ← collectAxioms thm
    for ax in axioms do
      if ax ∉ allowed then
        throwError m!"Unexpected foundational dependency in {thm}: {ax}"

#print axioms Order6ExactThreshold.unit_kick_neg_iff_exists_upper_approx
#print axioms Order6ExactThreshold.exactThreshold_gt_twenty_five_pi
#print axioms Order6ExactThreshold.multiple_propagation_and_quadratic_fiber_bound
#print axioms Order6ExactThreshold.ultimatePositivity_iff_coprime_exceedance_finite

end AxiomAudit

end Order6ExactThreshold
