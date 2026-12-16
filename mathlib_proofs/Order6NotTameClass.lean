import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Zero-`sorry` Mathlib Formal Non-Implication Certificate (`Order6NotTameClass.lean`)

Proves directly against the exact definitions of Levent Alpöge's `SkolemPositivity.lean`
(`Mathlib` rev `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, `leanprover/lean4:v4.36.0`) that the
Order-6 Gaussian-Pythagorean unit-kick integer recurrence
  `a    = [-244140625, 8593750, -419375, 37300, -671, 22]`
  `init = [0, 824, 57264, 280104, 22933344, 2428840984]`
satisfies `IsRecList a init ∧ a.length = 6` while **refuting**
`ClassesSatisfy (fun _ β Q => IsTameClass β Q) a.length (listRecurrence a init)` on residue class
`r = 0`:

```lean
theorem exists_order6_recList_not_classesSatisfy_isTameClass :
    ∃ a init : List ℤ,
      IsRecList a init ∧
      a.length = 6 ∧
      ¬ ClassesSatisfy (fun _ β Q => IsTameClass β Q) a.length (listRecurrence a init)
```

Zero `sorry`, zero custom axioms (`[propext, Classical.choice, Quot.sound]`), zero `native_decide`.
-/

namespace Order6PositivityBoundary

/-! ## 1. Verbatim Specification Definitions from `SkolemPositivity.lean` (lines 16–115) -/

noncomputable section

open Polynomial

def recurrenceCharPoly {k : ℕ} (a : Fin k → ℤ) : Polynomial ℚ :=
  Polynomial.X ^ k - ∑ i : Fin k, Polynomial.C (a i : ℚ) * Polynomial.X ^ (i : ℕ)

def torsionBound (d : ℕ) : ℕ := (2 * d) ^ (d + 1)

def expPolySum {F : Type*} [Field F] {n : ℕ} (α : Fin n → F) (P : Fin n → F[X]) (k : ℕ) : F :=
  ∑ i, (P i).eval (k : F) * α i ^ k

def skolemPeriod (N : ℕ) : ℕ := (torsionBound N.factorial).factorial

def recurrenceStep (a w : List ℤ) : List ℤ := w.tail ++ [(List.zipWith (· * ·) a w).sum]

def listRecurrence (a init : List ℤ) (m : ℕ) : ℤ := ((recurrenceStep a)^[m] init).headD 0

def IsClassForm (u : ℕ → ℤ) (L r : ℕ) {s : ℕ} (β : Fin s → ℂ) (Q : Fin s → ℂ[X]) : Prop :=
  Function.Injective β ∧ (∀ i, β i ≠ 0) ∧ (∀ i, Q i ≠ 0) ∧
    ∀ m, (u (L * m + r) : ℂ) = expPolySum β Q m

def IsRecList (a init : List ℤ) : Prop :=
  init.length = a.length ∧ (recurrenceCharPoly fun i : Fin a.length => a.get i).coeff 0 ≠ 0

def dominantModulus {s : ℕ} (β : Fin s → ℂ) : ℝ :=
  ((Finset.univ.sup fun i => ‖β i‖₊ : NNReal) : ℝ)

def dominantIndices {s : ℕ} (β : Fin s → ℂ) : Finset (Fin s) :=
  Finset.univ.filter fun i => ‖β i‖ = dominantModulus β

def dominantPart {s : ℕ} (β : Fin s → ℂ) (Q : Fin s → ℂ[X]) (x : ℝ) (m : ℕ) : ℝ :=
  (∑ i ∈ dominantIndices β, (Q i).eval (x : ℂ) * β i ^ m).re

def dominantDegree {s : ℕ} (β : Fin s → ℂ) (Q : Fin s → ℂ[X]) : ℕ :=
  (dominantIndices β).sup fun i => (Q i).natDegree

def dominantLead {s : ℕ} (β : Fin s → ℂ) (Q : Fin s → ℂ[X]) (m : ℕ) : ℝ :=
  (∑ i ∈ dominantIndices β, (Q i).coeff (dominantDegree β Q) * β i ^ m).re

def dominantCount {s : ℕ} (β : Fin s → ℂ) (Q : Fin s → ℂ[X]) : ℕ :=
  ∑ i ∈ dominantIndices β, ((Q i).natDegree + 1)

def IsStableClass {s : ℕ} (β : Fin s → ℂ) (Q : Fin s → ℂ[X]) : Prop :=
  ∃ X : ℝ, ∀ x : ℝ, X ≤ x → ∀ m : ℕ, 0 ≤ dominantPart β Q x m

def IsOscillatingClass {s : ℕ} (β : Fin s → ℂ) (Q : Fin s → ℂ[X]) : Prop :=
  ∃ m : ℕ, dominantLead β Q m < 0

def IsCriticalClass (c : ℝ) {s : ℕ} (β : Fin s → ℂ) (Q : Fin s → ℂ[X]) : Prop :=
  ∃ (l z : ℂ) (A B C : ℝ), ‖l‖ = 1 ∧ ‖z‖ = 1 ∧ 0 < A ∧ 0 < |B| ∧ |B| < c * A ∧
    ∀ (x : ℝ) (m : ℕ), dominantPart β Q x m =
      dominantModulus β ^ m * ((A * x + C) * (1 - (l ^ m / z).re) + B * (l ^ m / z).im)

def IsTameClass {s : ℕ} (β : Fin s → ℂ) (Q : Fin s → ℂ[X]) : Prop :=
  IsStableClass β Q ∨ IsOscillatingClass β Q ∨ dominantCount β Q ≤ 5 ∨ dominantCount β Q = 7 ∨
    (dominantCount β Q = 6 ∧ ¬IsCriticalClass 7 β Q)

def ClassesSatisfy (P : (s : ℕ) → (Fin s → ℂ) → (Fin s → ℂ[X]) → Prop) (k : ℕ) (u : ℕ → ℤ) :
    Prop :=
  ∀ r < skolemPeriod k, ∀ (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]),
    IsClassForm u (skolemPeriod k) r β Q → 0 < s → P s β Q

/-! ## 2. Witness Definitions & Exact Shift-Register Closed Form -/

def aWit : List ℤ := [-244140625, 8593750, -419375, 37300, -671, 22]
def initWit : List ℤ := [0, 824, 57264, 280104, 22933344, 2428840984]

def gPow : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | n + 1 =>
    let p := gPow n
    (-7 * p.1 - 24 * p.2, 24 * p.1 - 7 * p.2)

def uClosed (n : ℕ) : ℤ :=
  25 * (n : ℤ) * ((25 : ℤ) ^ n - (gPow n).1) + (gPow n).2

lemma gPow_mod5 : ∀ n : ℕ, 1 ≤ n → (gPow n).1 % 5 = 3 ∧ (gPow n).2 % 5 = 4
  | 0, h => by omega
  | 1, _ => by decide
  | n + 2, _ => by
      obtain ⟨h1, h2⟩ := gPow_mod5 (n + 1) (by omega)
      have hstep : gPow (n + 2) =
          (-7 * (gPow (n + 1)).1 - 24 * (gPow (n + 1)).2,
           24 * (gPow (n + 1)).1 - 7 * (gPow (n + 1)).2) := rfl
      rw [hstep]
      omega

lemma gPow_im_ne_zero {n : ℕ} (hn : 1 ≤ n) : (gPow n).2 ≠ 0 := by
  have h := (gPow_mod5 n hn).2
  omega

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

lemma listRecurrence_eq_uClosed (n : ℕ) :
    listRecurrence aWit initWit n = uClosed n := by
  unfold listRecurrence
  rw [iterate_stateWin]
  rfl

lemma isRecList_aWit : IsRecList aWit initWit := by
  unfold IsRecList recurrenceCharPoly
  refine ⟨by decide, ?_⟩
  have hlen : aWit.length = 6 := by decide
  change (Polynomial.X ^ 6 - ∑ i : Fin 6, Polynomial.C ((aWit[i.val]'(by rw [hlen]; exact i.isLt) : ℤ) : ℚ) * Polynomial.X ^ (i : ℕ)).coeff 0 ≠ 0
  rw [Fin.sum_univ_six]
  simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow, Fin.val_zero, Fin.val_one, Fin.val_two]
  norm_num [aWit]

/-! ## 3. Complex Exponential-Polynomial Class Form on `r = 0` -/

def gammaC : ℂ := -7 + 24 * Complex.I
def gammaBarC : ℂ := -7 - 24 * Complex.I
def wC : ℂ := (-7 + 24 * Complex.I) / 25

lemma gPow_to_complex (n : ℕ) :
    (((gPow n).1 : ℂ) = (gammaC ^ n + gammaBarC ^ n) / 2) ∧
    (((gPow n).2 : ℂ) = (gammaC ^ n - gammaBarC ^ n) / (2 * Complex.I)) := by
  induction n with
  | zero =>
      simp [gPow, gammaC, gammaBarC]
  | succ n ih =>
      rcases ih with ⟨h1, h2⟩
      have hγ : gammaC ^ (n + 1) = gammaC ^ n * (-7 + 24 * Complex.I) := pow_succ gammaC n
      have hγb : gammaBarC ^ (n + 1) = gammaBarC ^ n * (-7 - 24 * Complex.I) := pow_succ gammaBarC n
      simp only [gPow, Int.cast_sub, Int.cast_mul, Int.cast_neg, Int.cast_ofNat, h1, h2, hγ, hγb]
      have hI2 : (Complex.I : ℂ) ^ 2 = -1 := Complex.I_sq
      have h2I : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
      constructor
      · field_simp [h2I]
        linear_combination (-24 * (gammaC ^ n - gammaBarC ^ n)) * hI2
      · rw [eq_div_iff h2I]
        calc ((24 * ((gammaC ^ n + gammaBarC ^ n) / 2) -
                7 * ((gammaC ^ n - gammaBarC ^ n) / (2 * Complex.I))) * (2 * Complex.I))
          _ = 24 * Complex.I * (gammaC ^ n + gammaBarC ^ n) -
                7 * (((gammaC ^ n - gammaBarC ^ n) / (2 * Complex.I)) * (2 * Complex.I)) := by ring
          _ = 24 * Complex.I * (gammaC ^ n + gammaBarC ^ n) - 7 * (gammaC ^ n - gammaBarC ^ n) := by
              rw [div_mul_cancel₀ _ h2I]
          _ = gammaC ^ n * (-7 + 24 * Complex.I) - gammaBarC ^ n * (-7 - 24 * Complex.I) := by ring

lemma norm_gammaC : ‖gammaC‖ = 25 := by
  rw [Complex.norm_def]
  have h : Complex.normSq gammaC = 625 := by
    simp [Complex.normSq_apply, gammaC]; norm_num
  rw [h, Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)]
  norm_num

lemma norm_gammaBarC : ‖gammaBarC‖ = 25 := by
  rw [Complex.norm_def]
  have h : Complex.normSq gammaBarC = 625 := by
    simp [Complex.normSq_apply, gammaBarC]; norm_num
  rw [h, Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)]
  norm_num

lemma norm_wC : ‖wC‖ = 1 := by
  have h : wC = gammaC / 25 := rfl
  rw [h, norm_div, norm_gammaC]
  norm_num

lemma gammaC_eq_25_mul_wC : gammaC = 25 * wC := by
  unfold wC gammaC; ring

lemma gammaBarC_eq_conj_gammaC : gammaBarC = starRingEnd ℂ gammaC := by
  apply Complex.ext <;> simp [gammaC, gammaBarC]

lemma gammaC_pow_re_im (n : ℕ) :
    (gammaC ^ n).re = ((gPow n).1 : ℝ) ∧ (gammaC ^ n).im = ((gPow n).2 : ℝ) := by
  obtain ⟨h1, h2⟩ := gPow_to_complex n
  have hconj : gammaBarC ^ n = starRingEnd ℂ (gammaC ^ n) := by
    rw [gammaBarC_eq_conj_gammaC, map_pow]
  have h2R : (2 : ℂ) = ((2 : ℝ) : ℂ) := by norm_num
  constructor
  · have h1' : ((gPow n).1 : ℂ) * ((2 : ℝ) : ℂ) = gammaC ^ n + starRingEnd ℂ (gammaC ^ n) := by
      rw [← h2R, ← hconj, h1, div_mul_cancel₀ _ two_ne_zero]
    have := congr_arg Complex.re h1'
    simp only [Complex.mul_re, Complex.intCast_re, Complex.intCast_im, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero, Complex.add_re, Complex.conj_re] at this
    linarith
  · have h2' : ((gPow n).2 : ℂ) * (((2 : ℝ) : ℂ) * Complex.I) = gammaC ^ n - starRingEnd ℂ (gammaC ^ n) := by
      rw [← h2R, ← hconj, h2, div_mul_cancel₀ _ (mul_ne_zero two_ne_zero Complex.I_ne_zero)]
    have := congr_arg Complex.im h2'
    simp only [Complex.mul_im, Complex.mul_re, Complex.intCast_re, Complex.intCast_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_one, mul_zero, add_zero, sub_zero, Complex.sub_im, Complex.conj_im] at this
    linarith

lemma wC_pow_re_im (n : ℕ) :
    (wC ^ n).re = ((gPow n).1 : ℝ) / (25 : ℝ) ^ n ∧
    (wC ^ n).im = ((gPow n).2 : ℝ) / (25 : ℝ) ^ n := by
  have hw : wC ^ n = gammaC ^ n / (25 : ℂ) ^ n := by
    rw [gammaC_eq_25_mul_wC, mul_pow, mul_div_cancel_left₀ _ (pow_ne_zero n (by norm_num))]
  obtain ⟨hre, him⟩ := gammaC_pow_re_im n
  have hcast : ((25 : ℂ) ^ n) = (((25 : ℝ) ^ n : ℝ) : ℂ) := by push_cast; rfl
  rw [hw, hcast, Complex.div_ofReal_re, Complex.div_ofReal_im, hre, him]
  exact ⟨rfl, rfl⟩

/-! ## 4. Fast Elementary Unit-Circle Dirichlet Pigeonhole Lemma (Zero `nlinarith`, Zero Trig) -/

lemma unit_norm_sq_eq_one (z : ℂ) (hz : ‖z‖ = 1) : z.re ^ 2 + z.im ^ 2 = 1 := by
  have h := congr_arg (· ^ 2) hz
  rw [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq, one_pow] at h
  exact h

lemma unit_re_im_bounds (z : ℂ) (hz : ‖z‖ = 1) :
    -1 ≤ z.re ∧ z.re ≤ 1 ∧ -1 ≤ z.im ∧ z.im ≤ 1 := by
  have hre := abs_le.mp ((Complex.abs_re_le_norm z).trans_eq hz)
  have him := abs_le.mp ((Complex.abs_im_le_norm z).trans_eq hz)
  exact ⟨hre.1, hre.2, him.1, him.2⟩

lemma unit_mul_conj (z : ℂ) (hz : ‖z‖ = 1) : z * starRingEnd ℂ z = 1 := by
  have hsq := unit_norm_sq_eq_one z hz
  apply Complex.ext
  · simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.one_re]
    have : z.re * z.re - z.im * -z.im = z.re ^ 2 + z.im ^ 2 := by ring
    rw [this, hsq]
  · simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.one_im]
    ring

lemma unit_norm_conj (z : ℂ) (hz : ‖z‖ = 1) : ‖starRingEnd ℂ z‖ = 1 := by
  rw [Complex.norm_def]
  have hsq := unit_norm_sq_eq_one z hz
  have hns : Complex.normSq (starRingEnd ℂ z) = 1 := by
    simp only [Complex.normSq_apply, Complex.conj_re, Complex.conj_im]
    have : z.re * z.re + -z.im * -z.im = z.re ^ 2 + z.im ^ 2 := by ring
    rw [this, hsq]
  rw [hns, Real.sqrt_one]

lemma exists_close_power_unit_circle (ζ : ℂ) (hnorm : ‖ζ‖ = 1) (δ : ℝ) (hδ : 0 < δ) :
    ∃ d : ℕ, 1 ≤ d ∧ ‖ζ ^ d - 1‖ < δ := by
  obtain ⟨M, hM⟩ := exists_nat_gt (4 / δ)
  have hMpos : 0 < M := by
    by_contra h0
    have hM0 : M = 0 := by omega
    subst hM0; simp at hM
    have : 0 < 4 / δ := div_pos (by norm_num) hδ
    linarith
  have hMRpos : (0 : ℝ) < M := Nat.cast_pos.mpr hMpos
  let box : Fin ((2 * M + 2) * (2 * M + 2) + 1) → Fin (2 * M + 2) × Fin (2 * M + 2) := fun k =>
    let z := ζ ^ (k : ℕ)
    let ix : ℕ := Int.toNat ⌊((z.re + 1) * (M : ℝ))⌋
    let iy : ℕ := Int.toNat ⌊((z.im + 1) * (M : ℝ))⌋
    (⟨min ix (2 * M + 1), by omega⟩, ⟨min iy (2 * M + 1), by omega⟩)
  have hCard : Fintype.card (Fin (2 * M + 2) × Fin (2 * M + 2)) <
      Fintype.card (Fin ((2 * M + 2) * (2 * M + 2) + 1)) := by
    simp [Fintype.card_prod, Fintype.card_fin]
  obtain ⟨i, j, hij, hEq⟩ := Fintype.exists_ne_map_eq_of_card_lt box hCard
  wlog hlt : (i : ℕ) < (j : ℕ) generalizing i j
  · exact this j i hij.symm hEq.symm (Nat.lt_of_le_of_ne (not_lt.mp hlt) (Fin.val_ne_of_ne hij.symm))
  refine ⟨(j : ℕ) - (i : ℕ), by omega, ?_⟩
  have hNormPow : ∀ n : ℕ, -1 ≤ (ζ ^ n).re ∧ (ζ ^ n).re ≤ 1 ∧ -1 ≤ (ζ ^ n).im ∧ (ζ ^ n).im ≤ 1 :=
    fun n => unit_re_im_bounds (ζ ^ n) (by rw [norm_pow, hnorm, one_pow])
  have hCoordClose : ∀ (a b : ℝ), -1 ≤ a → a ≤ 1 → -1 ≤ b → b ≤ 1 →
      min (Int.toNat ⌊(a + 1) * (M : ℝ)⌋) (2 * M + 1) =
        min (Int.toNat ⌊(b + 1) * (M : ℝ)⌋) (2 * M + 1) →
      |a - b| < 1 / (M : ℝ) := by
    intro a b ha1 ha2 hb1 hb2 hmin
    have hfa0 : 0 ≤ ⌊(a + 1) * (M : ℝ)⌋ := Int.floor_nonneg.mpr (mul_nonneg (by linarith) (le_of_lt hMRpos))
    have hfb0 : 0 ≤ ⌊(b + 1) * (M : ℝ)⌋ := Int.floor_nonneg.mpr (mul_nonneg (by linarith) (le_of_lt hMRpos))
    have hfa_le : ⌊(a + 1) * (M : ℝ)⌋ ≤ (2 * M : ℕ) := by
      rw [Int.floor_le_iff]; push_cast
      have : (a + 1) * (M : ℝ) ≤ 2 * (M : ℝ) := mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hMRpos)
      linarith
    have hfb_le : ⌊(b + 1) * (M : ℝ)⌋ ≤ (2 * M : ℕ) := by
      rw [Int.floor_le_iff]; push_cast
      have : (b + 1) * (M : ℝ) ≤ 2 * (M : ℝ) := mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hMRpos)
      linarith
    have hta : min (Int.toNat ⌊(a + 1) * (M : ℝ)⌋) (2 * M + 1) = Int.toNat ⌊(a + 1) * (M : ℝ)⌋ :=
      min_eq_left (by omega)
    have htb : min (Int.toNat ⌊(b + 1) * (M : ℝ)⌋) (2 * M + 1) = Int.toNat ⌊(b + 1) * (M : ℝ)⌋ :=
      min_eq_left (by omega)
    rw [hta, htb] at hmin
    have hflEq : ⌊(a + 1) * (M : ℝ)⌋ = ⌊(b + 1) * (M : ℝ)⌋ := by omega
    have ha_lo := Int.floor_le ((a + 1) * (M : ℝ))
    have ha_hi := Int.lt_floor_add_one ((a + 1) * (M : ℝ))
    have hb_lo := Int.floor_le ((b + 1) * (M : ℝ))
    have hb_hi := Int.lt_floor_add_one ((b + 1) * (M : ℝ))
    rw [hflEq] at ha_lo ha_hi
    have hDiff1 : -1 < (a - b) * (M : ℝ) := by linarith
    have hDiff2 : (a - b) * (M : ℝ) < 1 := by linarith
    rw [abs_lt]
    constructor
    · rw [← neg_div, div_lt_iff₀ hMRpos]; linarith
    · rw [lt_div_iff₀ hMRpos]; linarith
  have hiB := hNormPow i
  have hjB := hNormPow j
  have hEq1 : (box i).1.val = (box j).1.val := congr_arg (fun p => p.1.val) hEq
  have hEq2 : (box i).2.val = (box j).2.val := congr_arg (fun p => p.2.val) hEq
  have hReDiff := hCoordClose (ζ ^ (j : ℕ)).re (ζ ^ (i : ℕ)).re hjB.1 hjB.2.1 hiB.1 hiB.2.1 hEq1.symm
  have hImDiff := hCoordClose (ζ ^ (j : ℕ)).im (ζ ^ (i : ℕ)).im hjB.2.2.1 hjB.2.2.2 hiB.2.2.1 hiB.2.2.2 hEq2.symm
  have hSubNorm : ‖ζ ^ ((j : ℕ) - (i : ℕ)) - 1‖ = ‖ζ ^ (j : ℕ) - ζ ^ (i : ℕ)‖ := by
    have hj_split : ζ ^ (j : ℕ) = ζ ^ (i : ℕ) * ζ ^ ((j : ℕ) - (i : ℕ)) := by
      rw [← pow_add, Nat.add_sub_of_le (le_of_lt hlt)]
    have hFactor : ζ ^ (j : ℕ) - ζ ^ (i : ℕ) = ζ ^ (i : ℕ) * (ζ ^ ((j : ℕ) - (i : ℕ)) - 1) := by
      rw [hj_split]; ring
    rw [hFactor, norm_mul, norm_pow, hnorm, one_pow, one_mul]
  rw [hSubNorm]
  have hL1 : ‖ζ ^ (j : ℕ) - ζ ^ (i : ℕ)‖ ≤
      |(ζ ^ (j : ℕ) - ζ ^ (i : ℕ)).re| + |(ζ ^ (j : ℕ) - ζ ^ (i : ℕ)).im| :=
    Complex.norm_le_abs_re_add_abs_im _
  simp only [Complex.sub_re, Complex.sub_im] at hL1
  have h4M : 2 / (M : ℝ) < δ := by
    have : 4 < (M : ℝ) * δ := (div_lt_iff₀ hδ).mp hM
    rw [div_lt_iff₀ hMRpos]; linarith
  have hTwoDiv : (1 : ℝ) / (M : ℝ) + 1 / (M : ℝ) = 2 / (M : ℝ) := by ring
  linarith

lemma bracket_neg_of_fourth_quadrant (z : ℂ) (hz_norm : ‖z‖ = 1)
    (hz_re : 0 ≤ z.re) (hz_im : z.im < 0)
    (K δ : ℝ) (hK : 0 ≤ K) (hδpos : 0 < δ)
    (hδ_K : δ ≤ 1 / (3 * (K + 1))) (hz_small : -z.im ≤ (3 / 2) * δ) :
    K * (1 - z.re) + z.im < 0 := by
  have hz_sq : z.re ^ 2 + z.im ^ 2 = 1 := unit_norm_sq_eq_one z hz_norm
  obtain ⟨_, hz_re_le1, _, _⟩ := unit_re_im_bounds z hz_norm
  have h1m : 1 - z.re ≤ z.im ^ 2 := by
    have hId : z.im ^ 2 - (1 - z.re) = z.re * (1 - z.re) - (1 - (z.re ^ 2 + z.im ^ 2)) := by ring
    rw [hz_sq] at hId
    have hProd : 0 ≤ z.re * (1 - z.re) := mul_nonneg hz_re (by linarith)
    linarith
  have hKbound : 3 * (K + 1) * δ ≤ 1 := by
    have hpos : (0 : ℝ) < 3 * (K + 1) := by positivity
    have hle := (le_div_iff₀ hpos).mp hδ_K
    linarith
  have hKIm : K * (-z.im) ≤ 1 / 2 := by
    have h1 : K * (-z.im) ≤ K * ((3 / 2) * δ) := mul_le_mul_of_nonneg_left hz_small hK
    have h2 : K * δ ≤ (K + 1) * δ := mul_le_mul_of_nonneg_right (by linarith) hδpos.le
    linarith
  have hQuad1 : K * (1 - z.re) ≤ K * z.im ^ 2 := mul_le_mul_of_nonneg_left h1m hK
  have hQuad2 : (K * (-z.im)) * (-z.im) ≤ (1 / 2) * (-z.im) :=
    mul_le_mul_of_nonneg_right hKIm (by linarith)
  have hEqSq : K * z.im ^ 2 = (K * (-z.im)) * (-z.im) := by ring
  linarith

lemma exists_neg_bracket_unit_circle (ζ : ℂ) (hnorm : ‖ζ‖ = 1)
    (hImNe : ∀ k : ℕ, 1 ≤ k → (ζ ^ k).im ≠ 0) (K : ℝ) (hK : 0 ≤ K) :
    ∃ m : ℕ, K * (1 - (ζ ^ m).re) + (ζ ^ m).im < 0 := by
  have hδpos : (0 : ℝ) < min (1 / 4) (1 / (3 * (K + 1))) := by positivity
  generalize hδ_def : min (1 / 4) (1 / (3 * (K + 1))) = δ at hδpos
  have hδ_quarter : δ ≤ 1 / 4 := by rw [← hδ_def]; exact min_le_left _ _
  have hδ_K : δ ≤ 1 / (3 * (K + 1)) := by rw [← hδ_def]; exact min_le_right _ _
  obtain ⟨d, hd1, hdClose⟩ := exists_close_power_unit_circle ζ hnorm δ hδpos
  have hu_norm : ‖ζ ^ d‖ = 1 := by rw [norm_pow, hnorm, one_pow]
  have hu_re_diff : |(ζ ^ d).re - 1| < δ := by
    have h1 : |((ζ ^ d - 1).re)| ≤ ‖ζ ^ d - 1‖ := Complex.abs_re_le_norm _
    simp only [Complex.sub_re, Complex.one_re] at h1
    exact h1.trans_lt hdClose
  have hu_im_abs : |(ζ ^ d).im| < δ := by
    have h1 : |((ζ ^ d - 1).im)| ≤ ‖ζ ^ d - 1‖ := Complex.abs_im_le_norm _
    simp only [Complex.sub_im, Complex.one_im, sub_zero] at h1
    exact h1.trans_lt hdClose
  have hu_re : (3 : ℝ) / 4 < (ζ ^ d).re := by
    have := (abs_lt.mp hu_re_diff).1
    linarith
  have hu_im_ne : (ζ ^ d).im ≠ 0 := hImNe d hd1
  rcases lt_or_gt_of_ne hu_im_ne with hNeg | hPos
  · refine ⟨d, bracket_neg_of_fourth_quadrant (ζ ^ d) hu_norm (by linarith) hNeg K δ hK hδpos hδ_K ?_⟩
    have : -(ζ ^ d).im < δ := neg_lt.mp (abs_lt.mp hu_im_abs).1
    linarith
  · -- `0 < (ζ ^ d).im`: apply `exists_close_power_unit_circle` to `u = ζ ^ d` with radius `u.im / 2`!
    obtain ⟨r, hr1, hrClose⟩ :=
      exists_close_power_unit_circle (ζ ^ d) hu_norm ((ζ ^ d).im / 2) (half_pos hPos)
    obtain ⟨q, rfl⟩ : ∃ q : ℕ, r = q + 1 := ⟨r - 1, (Nat.sub_add_cancel hr1).symm⟩
    have hFactor : ((ζ ^ d) ^ (q + 1) - 1) * starRingEnd ℂ (ζ ^ d) =
        (ζ ^ d) ^ q - starRingEnd ℂ (ζ ^ d) := by
      rw [pow_succ, sub_mul, mul_assoc, unit_mul_conj (ζ ^ d) hu_norm, mul_one, one_mul]
    have hCloseConj : ‖(ζ ^ d) ^ q - starRingEnd ℂ (ζ ^ d)‖ < (ζ ^ d).im / 2 := by
      rw [← hFactor, norm_mul, unit_norm_conj (ζ ^ d) hu_norm, mul_one]
      exact hrClose
    have hReClose : |((ζ ^ d) ^ q).re - (ζ ^ d).re| < (ζ ^ d).im / 2 := by
      have h1 : |(((ζ ^ d) ^ q - starRingEnd ℂ (ζ ^ d)).re)| ≤
          ‖(ζ ^ d) ^ q - starRingEnd ℂ (ζ ^ d)‖ := Complex.abs_re_le_norm _
      simp only [Complex.sub_re, Complex.conj_re] at h1
      exact h1.trans_lt hCloseConj
    have hImClose : |((ζ ^ d) ^ q).im + (ζ ^ d).im| < (ζ ^ d).im / 2 := by
      have h1 : |(((ζ ^ d) ^ q - starRingEnd ℂ (ζ ^ d)).im)| ≤
          ‖(ζ ^ d) ^ q - starRingEnd ℂ (ζ ^ d)‖ := Complex.abs_im_le_norm _
      simp only [Complex.sub_im, Complex.conj_im, sub_neg_eq_add] at h1
      exact h1.trans_lt hCloseConj
    have hu_im_lt : (ζ ^ d).im < δ := (abs_lt.mp hu_im_abs).2
    have hq_re : 0 ≤ ((ζ ^ d) ^ q).re := by
      have := (abs_lt.mp hReClose).1
      linarith
    have hq_im_neg : ((ζ ^ d) ^ q).im < 0 := by
      have := (abs_lt.mp hImClose).2
      linarith
    have hq_im_small : -((ζ ^ d) ^ q).im ≤ (3 / 2) * δ := by
      have := (abs_lt.mp hImClose).1
      linarith
    refine ⟨d * q, ?_⟩
    rw [pow_mul]
    exact bracket_neg_of_fourth_quadrant ((ζ ^ d) ^ q)
      (by rw [norm_pow, hu_norm, one_pow]) hq_re hq_im_neg K δ hK hδpos hδ_K hq_im_small

/-! ## 5. Main Theorem: Refuting `ClassesSatisfy IsTameClass` on `r = 0` -/

lemma not_isTameClass_at_period (L : ℕ) (hLpos : 0 < L) :
    ∃ (β : Fin 3 → ℂ) (Q : Fin 3 → ℂ[X]),
      IsClassForm (listRecurrence aWit initWit) L 0 β Q ∧ ¬ IsTameClass β Q := by
  have hL_ge1 : 1 ≤ L := hLpos
  let β : Fin 3 → ℂ := fun i =>
    if i = 0 then ((25 : ℂ) ^ L) else if i = 1 then gammaC ^ L else gammaBarC ^ L
  let Q : Fin 3 → ℂ[X] := fun i =>
    if i = 0 then Polynomial.C (25 * (L : ℂ)) * Polynomial.X
    else if i = 1 then Polynomial.C (-(25 * (L : ℂ)) / 2) * Polynomial.X + Polynomial.C (-Complex.I / 2)
    else Polynomial.C (-(25 * (L : ℂ)) / 2) * Polynomial.X + Polynomial.C (Complex.I / 2)
  refine ⟨β, Q, ?_, ?_⟩
  · -- Part A: `IsClassForm (listRecurrence aWit initWit) L 0 β Q`
    have hImL_ne : (gPow L).2 ≠ 0 := gPow_im_ne_zero hL_ge1
    have hGammaIm : (gammaC ^ L).im = ((gPow L).2 : ℝ) := (gammaC_pow_re_im L).2
    have hGammaBarIm : (gammaBarC ^ L).im = -((gPow L).2 : ℝ) := by
      have hconj : gammaBarC ^ L = starRingEnd ℂ (gammaC ^ L) := by
        rw [gammaBarC_eq_conj_gammaC, map_pow]
      rw [hconj, Complex.conj_im, hGammaIm]
    have h25Im : (((25 : ℂ) ^ L)).im = 0 := by
      have : ((25 : ℂ) ^ L) = (((25 : ℝ) ^ L : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.ofReal_im]
    have hImRealNe : ((gPow L).2 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hImL_ne
    have hInj : Function.Injective β := by
      intro i j hij
      have him := congr_arg Complex.im hij
      fin_cases i <;> fin_cases j <;>
        simp [β, h25Im, hGammaIm, hGammaBarIm, hImL_ne] at him ⊢ <;>
        exact False.elim (hImRealNe (by linarith))
    have hNormβ : ∀ i : Fin 3, ‖β i‖ = (25 : ℝ) ^ L := by
      intro i
      fin_cases i <;> simp [β, norm_pow, norm_gammaC, norm_gammaBarC]
    have hβ_ne : ∀ i : Fin 3, β i ≠ 0 := by
      intro i h0
      have := hNormβ i
      rw [h0, norm_zero] at this
      have hpos : (0 : ℝ) < (25 : ℝ) ^ L := by positivity
      linarith
    have hLC_ne : (25 * (L : ℂ)) ≠ 0 := by
      have : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      exact mul_ne_zero (by norm_num) this
    have hDegQ : ∀ i : Fin 3, (Q i).natDegree = 1 := by
      intro i
      fin_cases i
      · dsimp [Q]
        rw [Polynomial.natDegree_C_mul_X _ hLC_ne]
      · dsimp [Q]
        have hc : (-(25 * (L : ℂ)) / 2) ≠ 0 := div_ne_zero (neg_ne_zero.mpr hLC_ne) two_ne_zero
        rw [Polynomial.natDegree_linear hc]
      · dsimp [Q]
        have hc : (-(25 * (L : ℂ)) / 2) ≠ 0 := div_ne_zero (neg_ne_zero.mpr hLC_ne) two_ne_zero
        rw [Polynomial.natDegree_linear hc]
    have hQ_ne : ∀ i : Fin 3, Q i ≠ 0 := by
      intro i h0
      have := hDegQ i
      rw [h0, Polynomial.natDegree_zero] at this
      omega
    refine ⟨hInj, hβ_ne, hQ_ne, ?_⟩
    intro m
    rw [Nat.add_zero, listRecurrence_eq_uClosed]
    unfold uClosed expPolySum
    push_cast
    obtain ⟨h1, h2⟩ := gPow_to_complex (L * m)
    rw [h1, h2, Fin.sum_univ_three]
    have h10 : (1 : Fin 3) ≠ 0 := by decide
    have h20 : (2 : Fin 3) ≠ 0 := by decide
    have h21 : (2 : Fin 3) ≠ 1 := by decide
    simp only [β, Q, h10, h20, h21, ↓reduceIte,
      Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X, ← pow_mul]
    have h2I : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
    have hI2 : (Complex.I : ℂ) ^ 2 = -1 := Complex.I_sq
    field_simp [h2I]
    linear_combination (gammaC ^ (L * m) - gammaBarC ^ (L * m)) * hI2
  · -- Part B: `¬ IsTameClass β Q`
    intro hTame
    have hNormβ : ∀ i : Fin 3, ‖β i‖ = (25 : ℝ) ^ L := by
      intro i
      fin_cases i <;> simp [β, norm_pow, norm_gammaC, norm_gammaBarC]
    have hLC_ne : (25 * (L : ℂ)) ≠ 0 := by
      have : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      exact mul_ne_zero (by norm_num) this
    have hDegQ : ∀ i : Fin 3, (Q i).natDegree = 1 := by
      intro i
      fin_cases i
      · dsimp [Q]; rw [Polynomial.natDegree_C_mul_X _ hLC_ne]
      · dsimp [Q]
        have hc : (-(25 * (L : ℂ)) / 2) ≠ 0 := div_ne_zero (neg_ne_zero.mpr hLC_ne) two_ne_zero
        rw [Polynomial.natDegree_linear hc]
      · dsimp [Q]
        have hc : (-(25 * (L : ℂ)) / 2) ≠ 0 := div_ne_zero (neg_ne_zero.mpr hLC_ne) two_ne_zero
        rw [Polynomial.natDegree_linear hc]
    have hNormNN : ∀ i : Fin 3, ‖β i‖₊ = ‖β 0‖₊ := by
      intro i
      rw [← NNReal.coe_inj, coe_nnNorm, coe_nnNorm, hNormβ i, hNormβ 0]
    have hDomMod : dominantModulus β = (25 : ℝ) ^ L := by
      unfold dominantModulus
      have hSup : (Finset.univ.sup fun i : Fin 3 => ‖β i‖₊) = ‖β 0‖₊ := by
        apply le_antisymm
        · apply Finset.sup_le
          intro i _
          rw [hNormNN i]
        · exact Finset.le_sup (f := fun i : Fin 3 => ‖β i‖₊) (Finset.mem_univ (0 : Fin 3))
      rw [hSup, coe_nnNorm, hNormβ 0]
    have hDomIdx : dominantIndices β = Finset.univ := by
      ext i
      simp [dominantIndices, hDomMod, hNormβ i]
    have hDomCount : dominantCount β Q = 6 := by
      unfold dominantCount
      rw [hDomIdx, Fin.sum_univ_three, hDegQ 0, hDegQ 1, hDegQ 2]
    let lC : ℂ := wC ^ L
    have hl_norm : ‖lC‖ = 1 := by unfold lC; rw [norm_pow, norm_wC, one_pow]
    have h10 : (1 : Fin 3) ≠ 0 := by decide
    have h20 : (2 : Fin 3) ≠ 0 := by decide
    have h21 : (2 : Fin 3) ≠ 1 := by decide
    have h25R : (25 : ℂ) = ((25 : ℝ) : ℂ) := by norm_num
    have h2R : (2 : ℂ) = ((2 : ℝ) : ℂ) := by norm_num
    have hLR : (L : ℂ) = ((L : ℝ) : ℂ) := by push_cast; rfl
    have hDomPart : ∀ (x : ℝ) (m : ℕ),
        dominantPart β Q x m =
          ((25 : ℝ) ^ L) ^ m * ((25 * (L : ℝ) * x) * (1 - (lC ^ m).re) + (lC ^ m).im) := by
      intro x m
      unfold dominantPart
      rw [hDomIdx, Fin.sum_univ_three]
      have hγ1 : gammaC ^ L = ((25 : ℂ) ^ L) * lC := by
        unfold lC; rw [gammaC_eq_25_mul_wC, mul_pow]
      have hγ2 : gammaBarC ^ L = ((25 : ℂ) ^ L) * starRingEnd ℂ lC := by
        unfold lC; rw [gammaBarC_eq_conj_gammaC, gammaC_eq_25_mul_wC, map_mul, map_ofNat, mul_pow, ← map_pow]
      simp only [β, Q, h10, h20, h21, ↓reduceIte,
        Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X, hγ1, hγ2,
        mul_pow, ← map_pow]
      have h25pow : ((25 : ℂ) ^ L) ^ m = ((((25 : ℝ) ^ L) ^ m : ℝ) : ℂ) := by push_cast; rfl
      rw [h25pow, h25R, h2R, hLR]
      simp only [← Complex.ofReal_mul, ← Complex.ofReal_neg, ← Complex.ofReal_div,
        Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im,
        Complex.div_ofReal_re, Complex.div_ofReal_im, Complex.neg_re, Complex.neg_im,
        Complex.I_re, Complex.I_im, Complex.conj_re, Complex.conj_im]
      ring
    have hDomDeg : dominantDegree β Q = 1 := by
      unfold dominantDegree
      rw [hDomIdx]
      apply le_antisymm
      · apply Finset.sup_le; intro i _; rw [hDegQ i]
      · have hle := Finset.le_sup (f := fun i : Fin 3 => (Q i).natDegree) (Finset.mem_univ (0 : Fin 3))
        rwa [hDegQ 0] at hle
    have hNotOsc : ¬ IsOscillatingClass β Q := by
      rintro ⟨m, hm⟩
      unfold dominantLead at hm
      rw [hDomIdx, hDomDeg, Fin.sum_univ_three] at hm
      have hγ1 : gammaC ^ L = ((25 : ℂ) ^ L) * lC := by
        unfold lC; rw [gammaC_eq_25_mul_wC, mul_pow]
      have hγ2 : gammaBarC ^ L = ((25 : ℂ) ^ L) * starRingEnd ℂ lC := by
        unfold lC; rw [gammaBarC_eq_conj_gammaC, gammaC_eq_25_mul_wC, map_mul, map_ofNat, mul_pow, ← map_pow]
      have hc0 : (Q 0).coeff 1 = 25 * (L : ℂ) := by simp [Q]
      have hc1 : (Q 1).coeff 1 = -(25 * (L : ℂ)) / 2 := by simp [Q, h10]
      have hc2 : (Q 2).coeff 1 = -(25 * (L : ℂ)) / 2 := by simp [Q, h20, h21]
      simp only [β, h10, h20, h21, ↓reduceIte, hc0, hc1, hc2, hγ1, hγ2, mul_pow, ← map_pow] at hm
      have h25pow : ((25 : ℂ) ^ L) ^ m = ((((25 : ℝ) ^ L) ^ m : ℝ) : ℂ) := by push_cast; rfl
      rw [h25pow, h25R, h2R, hLR] at hm
      simp only [← Complex.ofReal_mul, ← Complex.ofReal_neg, ← Complex.ofReal_div,
        Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.conj_re, Complex.conj_im] at hm
      have hLeadEq : (((25 : ℝ) ^ L) ^ m * (25 * (L : ℝ) * (1 - (lC ^ m).re))) < 0 := by linarith
      have hReLe1 : (lC ^ m).re ≤ 1 :=
        (unit_re_im_bounds (lC ^ m) (by rw [norm_pow, hl_norm, one_pow])).2.1
      have hSubNonneg : 0 ≤ 1 - (lC ^ m).re := by linarith
      have hNonneg : 0 ≤ (((25 : ℝ) ^ L) ^ m * (25 * (L : ℝ) * (1 - (lC ^ m).re))) := by positivity
      linarith
    have hCrit : IsCriticalClass 7 β Q := by
      refine ⟨lC, 1, 25 * (L : ℝ), 1, 0, hl_norm, norm_one, by positivity, by norm_num, ?_, ?_⟩
      · rw [abs_one]
        have : (1 : ℝ) ≤ (L : ℝ) := Nat.one_le_cast.mpr hL_ge1
        linarith
      · intro x m
        rw [hDomPart, hDomMod]
        simp
    have hNotStable : ¬ IsStableClass β Q := by
      rintro ⟨X, hX⟩
      let x : ℝ := max X 0
      have hxX : X ≤ x := le_max_left X 0
      have hx0 : 0 ≤ x := le_max_right X 0
      have hlImNe : ∀ k : ℕ, 1 ≤ k → (lC ^ k).im ≠ 0 := by
        intro k hk
        unfold lC
        rw [← pow_mul, (wC_pow_re_im (L * k)).2]
        have hLk : 1 ≤ L * k := Nat.mul_pos hLpos hk
        have hIntNe : ((gPow (L * k)).2 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (gPow_im_ne_zero hLk)
        exact div_ne_zero hIntNe (by positivity)
      obtain ⟨m, hmNeg⟩ :=
        exists_neg_bracket_unit_circle lC hl_norm hlImNe (25 * (L : ℝ) * x) (by positivity)
      have hStabM := hX x hxX m
      rw [hDomPart] at hStabM
      have hPosFactor : 0 < ((25 : ℝ) ^ L) ^ m := by positivity
      have hMulNeg : ((25 : ℝ) ^ L) ^ m * ((25 * (L : ℝ) * x) * (1 - (lC ^ m).re) + (lC ^ m).im) < 0 :=
        mul_neg_of_pos_of_neg hPosFactor hmNeg
      linarith
    rcases hTame with hS | hO | hC5 | hC7 | ⟨_, hNCrit⟩
    · exact hNotStable hS
    · exact hNotOsc hO
    · omega
    · omega
    · exact hNCrit hCrit

theorem exists_order6_recList_not_classesSatisfy_isTameClass :
    ∃ a init : List ℤ,
      IsRecList a init ∧
      a.length = 6 ∧
      ¬ ClassesSatisfy (fun _ β Q => IsTameClass β Q) a.length (listRecurrence a init) := by
  refine ⟨aWit, initWit, isRecList_aWit, by decide, ?_⟩
  intro hCS
  have hLen : aWit.length = 6 := by decide
  rw [hLen] at hCS
  have hLpos : 0 < skolemPeriod 6 := Nat.factorial_pos _
  obtain ⟨β, Q, hCF, hNotTame⟩ := not_isTameClass_at_period (skolemPeriod 6) hLpos
  exact hNotTame (hCS 0 hLpos 3 β Q hCF (by decide))

end

#print axioms exists_order6_recList_not_classesSatisfy_isTameClass

end Order6PositivityBoundary
