import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Command
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Multi-Frequency Higher-Order (`dominantCount ≥ 8`) Critical LRS Positivity
(`Order8MultiFrequencyPositivity.lean`)

Formalized in Lean `v4.36.0` against stock `Mathlib` (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`)
with zero `sorry`, zero `native_decide`, and standard foundational dependencies
`{propext, Classical.choice, Quot.sound}`.

This module resolves the second structural gap outside Levent Alpöge's
`SkolemPositivity.IsTameClass` (`dominantCount ≥ 8`, starting at exact Order `8` and Order `10`
over the split-prime Gaussian-Pythagorean hypotenuse `R = 65 = 5 * 13` with roots
`γ_1 = -33 + 56i` and `γ_2 = 63 - 16i`):

1. **Exact Order-8 Integer Recurrence Escaping `SkolemPositivity.IsTameClass`
   (`exists_order8_recList_not_classesSatisfy_isTameClass`):**
   Constructs the non-degenerate Order-8 integer linear recurrence
   `P_8(X) = (X - 65)^2 (X^2 + 66X + 4225)^2 (X^2 - 126X + 4225)` (`a.length = 8`), proves via an
   elementary `(Im = 0, mod 5, mod 13)` signature table that all `5` dominant `L`-th power roots
   `65^L, γ_1^L, \bar{γ}_1^L, γ_2^L, \bar{γ}_2^L` remain distinct for every period `L ≥ 1`
   (`dominantCount = 2 + 2 + 2 + 1 + 1 = 8`), proves `¬ IsOscillatingClass` and `¬ IsStableClass`,
   and refutes `ClassesSatisfy (fun _ β Q => IsTameClass β Q) 8 (listRecurrence aWit8 initWit8)`.
2. **Unconditional Mixed-Degree Multi-Frequency Threshold Collapse
   (`mixed_degree_not_eventually_nonneg_of_two_beta_not_mem_span`,
   `order8_hypotenuse65_mixed_not_eventually_nonneg`):**
   Proves without any irrationality-measure or Baker hypothesis (via doubled convergent
   differences `2 * q_k` and `2 * (q_k - q_{k-1})` + telescoping error bounds) that for **every**
   irrational `α : ℝ`, every `β : ℝ` with `2 * β ∉ ℤ * α + ℤ`, every `R > 0`, `A > 0`, `B ≠ 0`,
   and `C : ℝ`, the mixed-degree sequence
   `R^n * ((A * n + C) * (1 - cos(2π n α)) + B * sin(2π n β))`
   fails `UltimatePositivity` (`∀ N, ∃ n ≥ N, u(n) < 0`)—collapsing the Order-6 `|B| = π * A`
   barrier all the way down to **`|B| = 0`**! Instantiates this directly on our hypotenuse-`65`
   integer family `A * n * (65^n - Re(γ_1^n)) + B_2 * Im(γ_2^n)` (`A ≥ 1, B_2 ≠ 0`, e.g.
   `A = 65, B_2 = 1` where `(B_2 / 65) / A = 1 / 4225 ≪ π`) via a modular `ℤ[i]` proof of
   `2 * alpha2 ∉ ℤ * alpha1 + ℤ`.
3. **Equal-Degree Order-10 Simultaneous Quadratic Diophantine Shield
   (`order10_neg_implies_simultaneous_inv_n_approx`,
   `order10_eventually_nonneg_of_simultaneous_lower_bound`):**
   For two degree-1 critical pairs (`dominantCount = 2 + 4 + 4 = 10`, `A_1 > 0, A_2 > 0`),
   completing the square proves that negativity at step `n` forces **both** frequencies into
   simultaneous `O(1 / n)` rational neighborhoods (`|n * α_1 - β_1 - m_1| < C_1 / n` and
   `|n * α_2 - β_2 - m_2| < C_2 / n`, simultaneous exponent `1` on `ℝ²`, strictly above 2D
   Dirichlet's generic exponent `1 / 2`).
-/

namespace Order8MultiFrequencyPositivity

noncomputable section

open Polynomial Real Complex Filter

/-! ## 1. Verbatim Specification Definitions from `SkolemPositivity.lean` -/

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

/-! ## 2. Split-Prime Hypotenuse-`65` Gaussian Powers & `(mod 5, mod 13)` Signature Table -/

/-- Powers of `γ_1 = -33 + 56i = (3 + 4i)(5 + 12i)` (`|γ_1| = 65`). -/
def g1Pow : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | n + 1 =>
    let p := g1Pow n
    (-33 * p.1 - 56 * p.2, 56 * p.1 - 33 * p.2)

/-- Powers of `γ_2 = 63 - 16i = (3 + 4i)(5 - 12i)` (`|γ_2| = 65`). -/
def g2Pow : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | n + 1 =>
    let p := g2Pow n
    (63 * p.1 + 16 * p.2, -16 * p.1 + 63 * p.2)

lemma g1Pow_mod5 : ∀ n : ℕ, 1 ≤ n →
    ((g1Pow n).1 % 5 = 2 ∧ (g1Pow n).2 % 5 = 1) ∨
    ((g1Pow n).1 % 5 = 3 ∧ (g1Pow n).2 % 5 = 4)
  | 0, h => by omega
  | 1, _ => Or.inl ⟨by decide, by decide⟩
  | n + 2, _ => by
      have ih := g1Pow_mod5 (n + 1) (by omega)
      have hstep : g1Pow (n + 2) =
          (-33 * (g1Pow (n + 1)).1 - 56 * (g1Pow (n + 1)).2,
           56 * (g1Pow (n + 1)).1 - 33 * (g1Pow (n + 1)).2) := rfl
      rw [hstep]
      rcases ih with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inr ⟨by omega, by omega⟩
      · exact Or.inl ⟨by omega, by omega⟩

lemma g2Pow_mod5 : ∀ n : ℕ, 1 ≤ n → (g2Pow n).1 % 5 = 3 ∧ (g2Pow n).2 % 5 = 4
  | 0, h => by omega
  | 1, _ => ⟨by decide, by decide⟩
  | n + 2, _ => by
      obtain ⟨h1, h2⟩ := g2Pow_mod5 (n + 1) (by omega)
      have hstep : g2Pow (n + 2) =
          (63 * (g2Pow (n + 1)).1 + 16 * (g2Pow (n + 1)).2,
           -16 * (g2Pow (n + 1)).1 + 63 * (g2Pow (n + 1)).2) := rfl
      rw [hstep]
      exact ⟨by omega, by omega⟩

lemma g1Pow_im_ne_zero {n : ℕ} (hn : 1 ≤ n) : (g1Pow n).2 ≠ 0 := by
  rcases g1Pow_mod5 n hn with ⟨_, h2⟩ | ⟨_, h2⟩ <;> omega

lemma g2Pow_im_ne_zero {n : ℕ} (hn : 1 ≤ n) : (g2Pow n).2 ≠ 0 := by
  have h2 := (g2Pow_mod5 n hn).2
  omega

/-- Divisibility of `γ_1^n` by `(3 + 2i)` in `ℤ[i]` (`3 * Re + 2 * Im ≡ 0 (mod 13)`). -/
lemma g1Pow_mod13 : ∀ n : ℕ, 1 ≤ n → (3 * (g1Pow n).1 + 2 * (g1Pow n).2) % 13 = 0
  | 0, h => by omega
  | 1, _ => by decide
  | n + 2, _ => by
      have hstep : g1Pow (n + 2) =
          (-33 * (g1Pow (n + 1)).1 - 56 * (g1Pow (n + 1)).2,
           56 * (g1Pow (n + 1)).1 - 33 * (g1Pow (n + 1)).2) := rfl
      rw [hstep]
      have halg : 3 * (-33 * (g1Pow (n + 1)).1 - 56 * (g1Pow (n + 1)).2) +
          2 * (56 * (g1Pow (n + 1)).1 - 33 * (g1Pow (n + 1)).2) =
          13 * ((g1Pow (n + 1)).1 - 18 * (g1Pow (n + 1)).2) := by ring
      rw [halg]
      omega

/-- Period-3 coprimality of `γ_2^n` to `(3 + 2i)` (`(3 * Re + 2 * Im) % 13 ∈ {1, 9, 3}`). -/
lemma g2Pow_mod13 : ∀ n : ℕ, 1 ≤ n →
    (3 * (g2Pow n).1 + 2 * (g2Pow n).2) % 13 = 1 ∨
    (3 * (g2Pow n).1 + 2 * (g2Pow n).2) % 13 = 9 ∨
    (3 * (g2Pow n).1 + 2 * (g2Pow n).2) % 13 = 3
  | 0, h => by omega
  | 1, _ => Or.inl (by decide)
  | n + 2, _ => by
      have hadd := g2Pow_mod13 (n + 1) (by omega)
      have hstep : g2Pow (n + 2) =
          (63 * (g2Pow (n + 1)).1 + 16 * (g2Pow (n + 1)).2,
           -16 * (g2Pow (n + 1)).1 + 63 * (g2Pow (n + 1)).2) := rfl
      rw [hstep]
      set r2 : ℤ := (g2Pow (n + 1)).1
      set i2 : ℤ := (g2Pow (n + 1)).2
      have h2 : 3 * (63 * r2 + 16 * i2) + 2 * (-16 * r2 + 63 * i2) =
          9 * (3 * r2 + 2 * i2) + 13 * (10 * r2 + 12 * i2) := by ring
      rw [h2]
      rcases hadd with ha | ha | ha
      · exact Or.inr (Or.inl (by omega))
      · exact Or.inr (Or.inr (by omega))
      · exact Or.inl (by omega)

/-! ## 3. Exact Order-8 Witness Refuting `ClassesSatisfy IsTameClass` -/

/-- Characteristic polynomial `(X - 65)^2 (X^2 + 66X + 4225)^2 (X^2 - 126X + 4225)`. -/
def aWit8 : List ℤ :=
  [-318644812890625, 9351942437500, -68617802500, 2216756100, -68131830, 524676, -3844, 124]

def initWit8 : List ℤ :=
  [0, 6424, 811152, -46516, 7110419232, 549101400704, -23496811088, 3462294161996724]

def uClosed8 (n : ℕ) : ℤ :=
  65 * (n : ℤ) * ((65 : ℤ) ^ n - (g1Pow n).1) + (g1Pow n).2 - ((65 : ℤ) ^ n - (g2Pow n).1)

lemma uClosed8_step8 (n : ℕ) :
    uClosed8 (n + 8) =
      -318644812890625 * uClosed8 n + 9351942437500 * uClosed8 (n + 1) -
      68617802500 * uClosed8 (n + 2) + 2216756100 * uClosed8 (n + 3) -
      68131830 * uClosed8 (n + 4) + 524676 * uClosed8 (n + 5) -
      3844 * uClosed8 (n + 6) + 124 * uClosed8 (n + 7) := by
  unfold uClosed8
  simp only [g1Pow, g2Pow, pow_succ, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
  ring

def stateWin8 (n : ℕ) : List ℤ :=
  [uClosed8 n, uClosed8 (n + 1), uClosed8 (n + 2), uClosed8 (n + 3),
   uClosed8 (n + 4), uClosed8 (n + 5), uClosed8 (n + 6), uClosed8 (n + 7)]

lemma recurrenceStep_stateWin8 (n : ℕ) :
    recurrenceStep aWit8 (stateWin8 n) = stateWin8 (n + 1) := by
  simp only [recurrenceStep, aWit8, stateWin8, List.tail_cons, List.zipWith_cons_cons,
    List.zipWith_nil_right, List.sum_cons, List.sum_nil, List.cons_append, List.nil_append]
  have h8 := uClosed8_step8 n
  have h1 : n + 1 + 1 = n + 2 := by omega
  have h2 : n + 1 + 2 = n + 3 := by omega
  have h3 : n + 1 + 3 = n + 4 := by omega
  have h4 : n + 1 + 4 = n + 5 := by omega
  have h5 : n + 1 + 5 = n + 6 := by omega
  have h6 : n + 1 + 6 = n + 7 := by omega
  have h7 : n + 1 + 7 = n + 8 := by omega
  rw [h1, h2, h3, h4, h5, h6, h7]
  congr 1; congr 1; congr 1; congr 1; congr 1; congr 1; congr 1; congr 1
  linarith

lemma iterate_stateWin8 (n : ℕ) :
    (recurrenceStep aWit8)^[n] initWit8 = stateWin8 n := by
  have h0 : initWit8 = stateWin8 0 := by decide
  rw [h0]
  have hGen : ∀ k m : ℕ, (recurrenceStep aWit8)^[k] (stateWin8 m) = stateWin8 (m + k) := by
    intro k
    induction k with
    | zero => intro m; simp
    | succ k ih =>
        intro m
        rw [Function.iterate_succ_apply, recurrenceStep_stateWin8, ih (m + 1)]
        congr 1; omega
  simpa using hGen n 0

lemma listRecurrence_eq_uClosed8 (n : ℕ) :
    listRecurrence aWit8 initWit8 n = uClosed8 n := by
  unfold listRecurrence
  rw [iterate_stateWin8]
  rfl

lemma isRecList_aWit8 : IsRecList aWit8 initWit8 := by
  unfold IsRecList recurrenceCharPoly
  refine ⟨by decide, ?_⟩
  have hlen : aWit8.length = 8 := by decide
  change (Polynomial.X ^ 8 - ∑ i : Fin 8,
    Polynomial.C ((aWit8[i.val]'(by rw [hlen]; exact i.isLt) : ℤ) : ℚ) *
      Polynomial.X ^ (i : ℕ)).coeff 0 ≠ 0
  rw [Fin.sum_univ_eight]
  simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow, Fin.val_zero, Fin.val_one, Fin.val_two]
  norm_num [aWit8]

def gamma1C : ℂ := -33 + 56 * Complex.I
def gamma1BarC : ℂ := -33 - 56 * Complex.I
def gamma2C : ℂ := 63 - 16 * Complex.I
def gamma2BarC : ℂ := 63 + 16 * Complex.I
def w1C : ℂ := (-33 + 56 * Complex.I) / 65
def w2C : ℂ := (63 - 16 * Complex.I) / 65

lemma gamma1BarC_eq_conj : gamma1BarC = starRingEnd ℂ gamma1C := by
  apply Complex.ext <;> simp [gamma1C, gamma1BarC]

lemma gamma2BarC_eq_conj : gamma2BarC = starRingEnd ℂ gamma2C := by
  apply Complex.ext <;> simp [gamma2C, gamma2BarC]

lemma gamma1C_eq_65_mul_w1C : gamma1C = 65 * w1C := by unfold gamma1C w1C; ring
lemma gamma2C_eq_65_mul_w2C : gamma2C = 65 * w2C := by unfold gamma2C w2C; ring

lemma norm_gamma1C : ‖gamma1C‖ = 65 := by
  rw [Complex.norm_def]
  have h : Complex.normSq gamma1C = 4225 := by simp [Complex.normSq_apply, gamma1C]; norm_num
  rw [h, Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)]; norm_num

lemma norm_gamma1BarC : ‖gamma1BarC‖ = 65 := by
  rw [gamma1BarC_eq_conj, Complex.norm_conj, norm_gamma1C]

lemma norm_gamma2C : ‖gamma2C‖ = 65 := by
  rw [Complex.norm_def]
  have h : Complex.normSq gamma2C = 4225 := by simp [Complex.normSq_apply, gamma2C]; norm_num
  rw [h, Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)]; norm_num

lemma norm_gamma2BarC : ‖gamma2BarC‖ = 65 := by
  rw [gamma2BarC_eq_conj, Complex.norm_conj, norm_gamma2C]

lemma norm_w1C : ‖w1C‖ = 1 := by
  have h : w1C = gamma1C / 65 := rfl
  rw [h, norm_div, norm_gamma1C]; norm_num

lemma norm_w2C : ‖w2C‖ = 1 := by
  have h : w2C = gamma2C / 65 := rfl
  rw [h, norm_div, norm_gamma2C]; norm_num

lemma g1Pow_pow_re_im (n : ℕ) :
    (gamma1C ^ n).re = ((g1Pow n).1 : ℝ) ∧ (gamma1C ^ n).im = ((g1Pow n).2 : ℝ) := by
  induction n with
  | zero => simp [g1Pow]
  | succ n ih =>
    rw [pow_succ, Complex.mul_re, Complex.mul_im, ih.1, ih.2]
    have hre1 : gamma1C.re = -33 := by simp [gamma1C]
    have him1 : gamma1C.im = 56 := by simp [gamma1C]
    rw [hre1, him1]
    simp only [g1Pow, Int.cast_sub, Int.cast_mul, Int.cast_neg, Int.cast_ofNat]
    constructor <;> ring

lemma g2Pow_pow_re_im (n : ℕ) :
    (gamma2C ^ n).re = ((g2Pow n).1 : ℝ) ∧ (gamma2C ^ n).im = ((g2Pow n).2 : ℝ) := by
  induction n with
  | zero => simp [g2Pow]
  | succ n ih =>
    rw [pow_succ, Complex.mul_re, Complex.mul_im, ih.1, ih.2]
    have hre2 : gamma2C.re = 63 := by simp [gamma2C]
    have him2 : gamma2C.im = -16 := by simp [gamma2C]
    rw [hre2, him2]
    simp only [g2Pow, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_ofNat]
    constructor <;> ring

lemma gamma1BarC_pow_re_im (n : ℕ) :
    (gamma1BarC ^ n).re = ((g1Pow n).1 : ℝ) ∧ (gamma1BarC ^ n).im = -((g1Pow n).2 : ℝ) := by
  rw [gamma1BarC_eq_conj, ← map_pow, Complex.conj_re, Complex.conj_im]
  exact ⟨(g1Pow_pow_re_im n).1, congrArg Neg.neg (g1Pow_pow_re_im n).2⟩

lemma gamma2BarC_pow_re_im (n : ℕ) :
    (gamma2BarC ^ n).re = ((g2Pow n).1 : ℝ) ∧ (gamma2BarC ^ n).im = -((g2Pow n).2 : ℝ) := by
  rw [gamma2BarC_eq_conj, ← map_pow, Complex.conj_re, Complex.conj_im]
  exact ⟨(g2Pow_pow_re_im n).1, congrArg Neg.neg (g2Pow_pow_re_im n).2⟩

lemma g1Pow_to_complex (n : ℕ) :
    (((g1Pow n).1 : ℂ) = (gamma1C ^ n + gamma1BarC ^ n) / 2) ∧
    (((g1Pow n).2 : ℂ) = (gamma1C ^ n - gamma1BarC ^ n) / (2 * Complex.I)) := by
  obtain ⟨hre, him⟩ := g1Pow_pow_re_im n
  obtain ⟨hbre, hbim⟩ := gamma1BarC_pow_re_im n
  constructor
  · have h2 : (2 : ℂ) ≠ 0 := two_ne_zero
    rw [eq_div_iff h2]
    apply Complex.ext
    · simp [hre, hbre]; ring
    · simp [him, hbim]
  · have h2I : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
    rw [eq_div_iff h2I]
    apply Complex.ext
    · simp [hre, hbre]
    · simp [him, hbim]; ring

lemma g2Pow_to_complex_re (n : ℕ) :
    ((g2Pow n).1 : ℂ) = (gamma2C ^ n + gamma2BarC ^ n) / 2 := by
  obtain ⟨hre, him⟩ := g2Pow_pow_re_im n
  obtain ⟨hbre, hbim⟩ := gamma2BarC_pow_re_im n
  have h2 : (2 : ℂ) ≠ 0 := two_ne_zero
  rw [eq_div_iff h2]
  apply Complex.ext
  · simp [hre, hbre]; ring
  · simp [him, hbim]

/-- Elementary 1D unit-circle pigeonhole & fourth-quadrant bracket lemma (reused for `¬ IsStableClass`). -/
private lemma unit_norm_sq_eq_one (z : ℂ) (hz : ‖z‖ = 1) : z.re ^ 2 + z.im ^ 2 = 1 := by
  have h := congr_arg (· ^ 2) hz
  rw [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq, one_pow] at h
  exact h

private lemma unit_re_im_bounds (z : ℂ) (hz : ‖z‖ = 1) :
    -1 ≤ z.re ∧ z.re ≤ 1 ∧ -1 ≤ z.im ∧ z.im ≤ 1 := by
  have hre := abs_le.mp ((Complex.abs_re_le_norm z).trans_eq hz)
  have him := abs_le.mp ((Complex.abs_im_le_norm z).trans_eq hz)
  exact ⟨hre.1, hre.2, him.1, him.2⟩

private lemma exists_close_power_unit_circle (ζ : ℂ) (hnorm : ‖ζ‖ = 1) (δ : ℝ) (hδ : 0 < δ) :
    ∃ d : ℕ, 1 ≤ d ∧ ‖ζ ^ d - 1‖ < δ := by
  obtain ⟨M, hM⟩ := exists_nat_gt (4 / δ)
  have hMpos : 0 < M := by
    by_contra h0
    have hM0 : M = 0 := by omega
    subst hM0; simp at hM
    linarith [div_pos (show (0 : ℝ) < 4 by norm_num) hδ]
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
    have hfa0 : 0 ≤ ⌊(a + 1) * (M : ℝ)⌋ := Int.floor_nonneg.mpr (mul_nonneg (by linarith) hMRpos.le)
    have hfb0 : 0 ≤ ⌊(b + 1) * (M : ℝ)⌋ := Int.floor_nonneg.mpr (mul_nonneg (by linarith) hMRpos.le)
    have hfa_le : ⌊(a + 1) * (M : ℝ)⌋ ≤ (2 * M : ℕ) := by
      rw [Int.floor_le_iff]; push_cast
      linarith [mul_le_mul_of_nonneg_right (show a + 1 ≤ 2 by linarith) hMRpos.le]
    have hfb_le : ⌊(b + 1) * (M : ℝ)⌋ ≤ (2 * M : ℕ) := by
      rw [Int.floor_le_iff]; push_cast
      linarith [mul_le_mul_of_nonneg_right (show b + 1 ≤ 2 by linarith) hMRpos.le]
    rw [min_eq_left (by omega), min_eq_left (by omega)] at hmin
    have hflEq : ⌊(a + 1) * (M : ℝ)⌋ = ⌊(b + 1) * (M : ℝ)⌋ := by omega
    have ha_lo := Int.floor_le ((a + 1) * (M : ℝ))
    have ha_hi := Int.lt_floor_add_one ((a + 1) * (M : ℝ))
    have hb_lo := Int.floor_le ((b + 1) * (M : ℝ))
    have hb_hi := Int.lt_floor_add_one ((b + 1) * (M : ℝ))
    rw [hflEq] at ha_lo ha_hi
    rw [abs_lt]
    exact ⟨by rw [← neg_div, div_lt_iff₀ hMRpos]; linarith, by rw [lt_div_iff₀ hMRpos]; linarith⟩
  have hiB := hNormPow i
  have hjB := hNormPow j
  have hReDiff := hCoordClose (ζ ^ (j : ℕ)).re (ζ ^ (i : ℕ)).re hjB.1 hjB.2.1 hiB.1 hiB.2.1
    (congr_arg (fun p => p.1.val) hEq).symm
  have hImDiff := hCoordClose (ζ ^ (j : ℕ)).im (ζ ^ (i : ℕ)).im hjB.2.2.1 hjB.2.2.2 hiB.2.2.1 hiB.2.2.2
    (congr_arg (fun p => p.2.val) hEq).symm
  have hSubNorm : ‖ζ ^ ((j : ℕ) - (i : ℕ)) - 1‖ = ‖ζ ^ (j : ℕ) - ζ ^ (i : ℕ)‖ := by
    have hj_split : ζ ^ (j : ℕ) = ζ ^ (i : ℕ) * ζ ^ ((j : ℕ) - (i : ℕ)) := by
      rw [← pow_add, Nat.add_sub_of_le hlt.le]
    have hFactor : ζ ^ (j : ℕ) - ζ ^ (i : ℕ) = ζ ^ (i : ℕ) * (ζ ^ ((j : ℕ) - (i : ℕ)) - 1) := by
      rw [hj_split]; ring
    rw [hFactor, norm_mul, norm_pow, hnorm, one_pow, one_mul]
  rw [hSubNorm]
  have hL1 := Complex.norm_le_abs_re_add_abs_im (ζ ^ (j : ℕ) - ζ ^ (i : ℕ))
  simp only [Complex.sub_re, Complex.sub_im] at hL1
  have h4M : 2 / (M : ℝ) < δ := by
    have : 4 < (M : ℝ) * δ := (div_lt_iff₀ hδ).mp hM
    rw [div_lt_iff₀ hMRpos]; linarith
  have hTwoDiv : (1 : ℝ) / (M : ℝ) + 1 / (M : ℝ) = 2 / (M : ℝ) := by ring
  linarith

private lemma bracket_neg_of_fourth_quadrant (z : ℂ) (hz_norm : ‖z‖ = 1)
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
    linarith [(le_div_iff₀ hpos).mp hδ_K]
  have hKIm : K * (-z.im) ≤ 1 / 2 := by
    have h1 : K * (-z.im) ≤ K * ((3 / 2) * δ) := mul_le_mul_of_nonneg_left hz_small hK
    have h2 : K * δ ≤ (K + 1) * δ := mul_le_mul_of_nonneg_right (by linarith) hδpos.le
    linarith
  have hQuad1 : K * (1 - z.re) ≤ K * z.im ^ 2 := mul_le_mul_of_nonneg_left h1m hK
  have hQuad2 : (K * (-z.im)) * (-z.im) ≤ (1 / 2) * (-z.im) :=
    mul_le_mul_of_nonneg_right hKIm (by linarith)
  have hEqSq : K * z.im ^ 2 = (K * (-z.im)) * (-z.im) := by ring
  linarith

private lemma exists_neg_bracket_unit_circle (ζ : ℂ) (hnorm : ‖ζ‖ = 1)
    (hImNe : ∀ k : ℕ, 1 ≤ k → (ζ ^ k).im ≠ 0) (K : ℝ) (hK : 0 ≤ K) :
    ∃ m : ℕ, K * (1 - (ζ ^ m).re) + (ζ ^ m).im < 0 := by
  have hδpos : (0 : ℝ) < min (1 / 4) (1 / (3 * (K + 1))) := by positivity
  generalize hδ_def : min (1 / 4) (1 / (3 * (K + 1))) = δ at hδpos
  have hδ_K : δ ≤ 1 / (3 * (K + 1)) := by rw [← hδ_def]; exact min_le_right _ _
  obtain ⟨d, hd1, hdClose⟩ := exists_close_power_unit_circle ζ hnorm δ hδpos
  have hu_norm : ‖ζ ^ d‖ = 1 := by rw [norm_pow, hnorm, one_pow]
  have hu_re_diff : |(ζ ^ d).re - 1| < δ := by
    have h1 := Complex.abs_re_le_norm (ζ ^ d - 1)
    simp only [Complex.sub_re, Complex.one_re] at h1
    exact h1.trans_lt hdClose
  have hu_im_abs : |(ζ ^ d).im| < δ := by
    have h1 := Complex.abs_im_le_norm (ζ ^ d - 1)
    simp only [Complex.sub_im, Complex.one_im, sub_zero] at h1
    exact h1.trans_lt hdClose
  have hδ_quarter : δ ≤ 1 / 4 := by rw [← hδ_def]; exact min_le_left _ _
  have hu_re : (3 : ℝ) / 4 < (ζ ^ d).re := by linarith [(abs_lt.mp hu_re_diff).1]
  rcases lt_or_gt_of_ne (hImNe d hd1) with hNeg | hPos
  · refine ⟨d, bracket_neg_of_fourth_quadrant (ζ ^ d) hu_norm (by linarith) hNeg K δ hK hδpos hδ_K ?_⟩
    linarith [neg_lt.mp (abs_lt.mp hu_im_abs).1]
  · obtain ⟨r, hr1, hrClose⟩ :=
      exists_close_power_unit_circle (ζ ^ d) hu_norm ((ζ ^ d).im / 2) (half_pos hPos)
    obtain ⟨q, rfl⟩ : ∃ q : ℕ, r = q + 1 := ⟨r - 1, (Nat.sub_add_cancel hr1).symm⟩
    have hunit_conj : (ζ ^ d) * starRingEnd ℂ (ζ ^ d) = 1 := by
      rw [mul_comm, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_eq_one,
        ← Complex.sq_norm, hu_norm, one_pow]
    have hFactor : ((ζ ^ d) ^ (q + 1) - 1) * starRingEnd ℂ (ζ ^ d) =
        (ζ ^ d) ^ q - starRingEnd ℂ (ζ ^ d) := by
      rw [pow_succ, sub_mul, mul_assoc, hunit_conj, mul_one, one_mul]
    have hCloseConj : ‖(ζ ^ d) ^ q - starRingEnd ℂ (ζ ^ d)‖ < (ζ ^ d).im / 2 := by
      rw [← hFactor, norm_mul, Complex.norm_conj, hu_norm, mul_one]
      exact hrClose
    have hReClose : |((ζ ^ d) ^ q).re - (ζ ^ d).re| < (ζ ^ d).im / 2 := by
      have h1 := Complex.abs_re_le_norm ((ζ ^ d) ^ q - starRingEnd ℂ (ζ ^ d))
      simp only [Complex.sub_re, Complex.conj_re] at h1
      exact h1.trans_lt hCloseConj
    have hImClose : |((ζ ^ d) ^ q).im + (ζ ^ d).im| < (ζ ^ d).im / 2 := by
      have h1 := Complex.abs_im_le_norm ((ζ ^ d) ^ q - starRingEnd ℂ (ζ ^ d))
      simp only [Complex.sub_im, Complex.conj_im, sub_neg_eq_add] at h1
      exact h1.trans_lt hCloseConj
    have hu_im_lt : (ζ ^ d).im < δ := (abs_lt.mp hu_im_abs).2
    refine ⟨d * q, ?_⟩
    rw [pow_mul]
    exact bracket_neg_of_fourth_quadrant ((ζ ^ d) ^ q)
      (by rw [norm_pow, hu_norm, one_pow])
      (by linarith [(abs_lt.mp hReClose).1])
      (by linarith [(abs_lt.mp hImClose).2])
      K δ hK hδpos hδ_K
      (by linarith [(abs_lt.mp hImClose).1])

/-- Five dominant `L`-th power roots for the Order-8 hypotenuse-`65` recurrence. -/
def betaOrder8 (L : ℕ) (i : Fin 5) : ℂ :=
  match i.val with
  | .zero => (65 : ℂ) ^ L
  | .succ .zero => gamma1C ^ L
  | .succ (.succ .zero) => gamma1BarC ^ L
  | .succ (.succ (.succ .zero)) => gamma2C ^ L
  | _ => gamma2BarC ^ L

/-- Five polynomial weights on residue class `r = 0` for `uClosed8`. -/
noncomputable def polyOrder8 (L : ℕ) (i : Fin 5) : ℂ[X] :=
  match i.val with
  | .zero => Polynomial.C (65 * (L : ℂ)) * Polynomial.X + Polynomial.C (-1 : ℂ)
  | .succ .zero => Polynomial.C (-(65 * (L : ℂ)) / 2) * Polynomial.X + Polynomial.C (-Complex.I / 2)
  | .succ (.succ .zero) => Polynomial.C (-(65 * (L : ℂ)) / 2) * Polynomial.X + Polynomial.C (Complex.I / 2)
  | _ => Polynomial.C (1 / 2 : ℂ)

lemma betaOrder8_mk0 (L : ℕ) (h : 0 < 5) : betaOrder8 L ⟨0, h⟩ = (65 : ℂ) ^ L := rfl
lemma betaOrder8_mk1 (L : ℕ) (h : 1 < 5) : betaOrder8 L ⟨1, h⟩ = gamma1C ^ L := rfl
lemma betaOrder8_mk2 (L : ℕ) (h : 2 < 5) : betaOrder8 L ⟨2, h⟩ = gamma1BarC ^ L := rfl
lemma betaOrder8_mk3 (L : ℕ) (h : 3 < 5) : betaOrder8 L ⟨3, h⟩ = gamma2C ^ L := rfl
lemma betaOrder8_mk4 (L : ℕ) (h : 4 < 5) : betaOrder8 L ⟨4, h⟩ = gamma2BarC ^ L := rfl

lemma polyOrder8_mk0 (L : ℕ) (h : 0 < 5) :
    polyOrder8 L ⟨0, h⟩ = Polynomial.C (65 * (L : ℂ)) * Polynomial.X + Polynomial.C (-1 : ℂ) := rfl
lemma polyOrder8_mk1 (L : ℕ) (h : 1 < 5) :
    polyOrder8 L ⟨1, h⟩ = Polynomial.C (-(65 * (L : ℂ)) / 2) * Polynomial.X + Polynomial.C (-Complex.I / 2) := rfl
lemma polyOrder8_mk2 (L : ℕ) (h : 2 < 5) :
    polyOrder8 L ⟨2, h⟩ = Polynomial.C (-(65 * (L : ℂ)) / 2) * Polynomial.X + Polynomial.C (Complex.I / 2) := rfl
lemma polyOrder8_mk3 (L : ℕ) (h : 3 < 5) :
    polyOrder8 L ⟨3, h⟩ = Polynomial.C (1 / 2 : ℂ) := rfl
lemma polyOrder8_mk4 (L : ℕ) (h : 4 < 5) :
    polyOrder8 L ⟨4, h⟩ = Polynomial.C (1 / 2 : ℂ) := rfl

/-- Pairwise distinctness of the 5 dominant `L`-th power roots `[65^L, γ_1^L, \bar{γ}_1^L, γ_2^L, \bar{γ}_2^L]`
for every period `L ≥ 1`, proved directly from the `(Im = 0, mod 5, mod 13)` signature table. -/
lemma order8_roots_injective (L : ℕ) (hL : 1 ≤ L) :
    Function.Injective (betaOrder8 L) := by
  intro i j hij
  have h0_im : (((65 : ℂ) ^ L)).im = 0 := by
    have : ((65 : ℂ) ^ L) = (((65 : ℝ) ^ L : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.ofReal_im]
  have h1_re : (gamma1C ^ L).re = ((g1Pow L).1 : ℝ) := (g1Pow_pow_re_im L).1
  have h1_im : (gamma1C ^ L).im = ((g1Pow L).2 : ℝ) := (g1Pow_pow_re_im L).2
  have h2_re : (gamma1BarC ^ L).re = ((g1Pow L).1 : ℝ) := (gamma1BarC_pow_re_im L).1
  have h2_im : (gamma1BarC ^ L).im = -((g1Pow L).2 : ℝ) := (gamma1BarC_pow_re_im L).2
  have h3_re : (gamma2C ^ L).re = ((g2Pow L).1 : ℝ) := (g2Pow_pow_re_im L).1
  have h3_im : (gamma2C ^ L).im = ((g2Pow L).2 : ℝ) := (g2Pow_pow_re_im L).2
  have h4_re : (gamma2BarC ^ L).re = ((g2Pow L).1 : ℝ) := (gamma2BarC_pow_re_im L).1
  have h4_im : (gamma2BarC ^ L).im = -((g2Pow L).2 : ℝ) := (gamma2BarC_pow_re_im L).2
  have hi1_ne : (g1Pow L).2 ≠ 0 := g1Pow_im_ne_zero hL
  have hi2_ne : (g2Pow L).2 ≠ 0 := g2Pow_im_ne_zero hL
  have h13_ne : ¬ ((g1Pow L).1 = (g2Pow L).1 ∧ (g1Pow L).2 = (g2Pow L).2) := by
    rintro ⟨hr, hi⟩
    have hm1 := g1Pow_mod13 L hL
    have hm2 := g2Pow_mod13 L hL
    rw [hr, hi] at hm1
    generalize (g2Pow L).1 = r2 at hm1 hm2
    generalize (g2Pow L).2 = i2 at hm1 hm2
    rcases hm2 with h | h | h <;> omega
  have h14_ne : ¬ ((g1Pow L).1 = (g2Pow L).1 ∧ (g1Pow L).2 = -(g2Pow L).2) := by
    rintro ⟨hr, hi⟩
    have hm1 := g1Pow_mod5 L hL
    obtain ⟨hm2r, hm2i⟩ := g2Pow_mod5 L hL
    generalize (g1Pow L).1 = r1 at hr hm1
    generalize (g1Pow L).2 = i1 at hi hm1
    generalize (g2Pow L).1 = r2 at hr hm2r
    generalize (g2Pow L).2 = i2 at hi hm2i
    rcases hm1 with ⟨h1r, h1i⟩ | ⟨h1r, h1i⟩ <;> omega
  have h23_ne : ¬ ((g1Pow L).1 = (g2Pow L).1 ∧ -(g1Pow L).2 = (g2Pow L).2) := by
    rintro ⟨hr, hi⟩; exact h14_ne ⟨hr, by omega⟩
  have h24_ne : ¬ ((g1Pow L).1 = (g2Pow L).1 ∧ -(g1Pow L).2 = -(g2Pow L).2) := by
    rintro ⟨hr, hi⟩; exact h13_ne ⟨hr, by omega⟩
  have hre_eq := congr_arg Complex.re hij
  have him_eq := congr_arg Complex.im hij
  fin_cases i <;> fin_cases j
  all_goals try rfl
  all_goals dsimp only at hre_eq him_eq
  · exfalso; rw [betaOrder8_mk0, betaOrder8_mk1, h0_im, h1_im] at him_eq
    exact hi1_ne (by exact_mod_cast him_eq.symm)
  · exfalso; rw [betaOrder8_mk0, betaOrder8_mk2, h0_im, h2_im] at him_eq
    exact hi1_ne (by exact_mod_cast (neg_eq_zero.mp him_eq.symm))
  · exfalso; rw [betaOrder8_mk0, betaOrder8_mk3, h0_im, h3_im] at him_eq
    exact hi2_ne (by exact_mod_cast him_eq.symm)
  · exfalso; rw [betaOrder8_mk0, betaOrder8_mk4, h0_im, h4_im] at him_eq
    exact hi2_ne (by exact_mod_cast (neg_eq_zero.mp him_eq.symm))
  · exfalso; rw [betaOrder8_mk1, betaOrder8_mk0, h1_im, h0_im] at him_eq
    exact hi1_ne (by exact_mod_cast him_eq)
  · exfalso; rw [betaOrder8_mk1, betaOrder8_mk2, h1_im, h2_im] at him_eq
    have : (2 : ℤ) * (g1Pow L).2 = 0 := by exact_mod_cast (show (2 : ℝ) * ((g1Pow L).2 : ℝ) = 0 by linarith)
    omega
  · exfalso; rw [betaOrder8_mk1, betaOrder8_mk3, h1_re, h3_re] at hre_eq
    rw [betaOrder8_mk1, betaOrder8_mk3, h1_im, h3_im] at him_eq
    exact h13_ne ⟨by exact_mod_cast hre_eq, by exact_mod_cast him_eq⟩
  · exfalso; rw [betaOrder8_mk1, betaOrder8_mk4, h1_re, h4_re] at hre_eq
    rw [betaOrder8_mk1, betaOrder8_mk4, h1_im, h4_im] at him_eq
    have hi_cast : ((g1Pow L).2 : ℝ) = ((-(g2Pow L).2 : ℤ) : ℝ) := by push_cast; exact him_eq
    exact h14_ne ⟨by exact_mod_cast hre_eq, by exact_mod_cast hi_cast⟩
  · exfalso; rw [betaOrder8_mk2, betaOrder8_mk0, h2_im, h0_im] at him_eq
    exact hi1_ne (by exact_mod_cast (neg_eq_zero.mp him_eq))
  · exfalso; rw [betaOrder8_mk2, betaOrder8_mk1, h2_im, h1_im] at him_eq
    have : (2 : ℤ) * (g1Pow L).2 = 0 := by exact_mod_cast (show (2 : ℝ) * ((g1Pow L).2 : ℝ) = 0 by linarith)
    omega
  · exfalso; rw [betaOrder8_mk2, betaOrder8_mk3, h2_re, h3_re] at hre_eq
    rw [betaOrder8_mk2, betaOrder8_mk3, h2_im, h3_im] at him_eq
    have hi_cast : ((-(g1Pow L).2 : ℤ) : ℝ) = ((g2Pow L).2 : ℝ) := by push_cast; exact him_eq
    exact h23_ne ⟨by exact_mod_cast hre_eq, by exact_mod_cast hi_cast⟩
  · exfalso; rw [betaOrder8_mk2, betaOrder8_mk4, h2_re, h4_re] at hre_eq
    rw [betaOrder8_mk2, betaOrder8_mk4, h2_im, h4_im] at him_eq
    have hi_cast : ((-(g1Pow L).2 : ℤ) : ℝ) = ((-(g2Pow L).2 : ℤ) : ℝ) := by push_cast; exact him_eq
    exact h24_ne ⟨by exact_mod_cast hre_eq, by exact_mod_cast hi_cast⟩
  · exfalso; rw [betaOrder8_mk3, betaOrder8_mk0, h3_im, h0_im] at him_eq
    exact hi2_ne (by exact_mod_cast him_eq)
  · exfalso; rw [betaOrder8_mk3, betaOrder8_mk1, h3_re, h1_re] at hre_eq
    rw [betaOrder8_mk3, betaOrder8_mk1, h3_im, h1_im] at him_eq
    exact h13_ne ⟨by exact_mod_cast hre_eq.symm, by exact_mod_cast him_eq.symm⟩
  · exfalso; rw [betaOrder8_mk3, betaOrder8_mk2, h3_re, h2_re] at hre_eq
    rw [betaOrder8_mk3, betaOrder8_mk2, h3_im, h2_im] at him_eq
    have hi_cast : ((-(g1Pow L).2 : ℤ) : ℝ) = ((g2Pow L).2 : ℝ) := by push_cast; exact him_eq.symm
    exact h23_ne ⟨by exact_mod_cast hre_eq.symm, by exact_mod_cast hi_cast⟩
  · exfalso; rw [betaOrder8_mk3, betaOrder8_mk4, h3_im, h4_im] at him_eq
    have : (2 : ℤ) * (g2Pow L).2 = 0 := by exact_mod_cast (show (2 : ℝ) * ((g2Pow L).2 : ℝ) = 0 by linarith)
    omega
  · exfalso; rw [betaOrder8_mk4, betaOrder8_mk0, h4_im, h0_im] at him_eq
    exact hi2_ne (by exact_mod_cast (neg_eq_zero.mp him_eq))
  · exfalso; rw [betaOrder8_mk4, betaOrder8_mk1, h4_re, h1_re] at hre_eq
    rw [betaOrder8_mk4, betaOrder8_mk1, h4_im, h1_im] at him_eq
    have hi_cast : ((g1Pow L).2 : ℝ) = ((-(g2Pow L).2 : ℤ) : ℝ) := by push_cast; exact him_eq.symm
    exact h14_ne ⟨by exact_mod_cast hre_eq.symm, by exact_mod_cast hi_cast⟩
  · exfalso; rw [betaOrder8_mk4, betaOrder8_mk2, h4_re, h2_re] at hre_eq
    rw [betaOrder8_mk4, betaOrder8_mk2, h4_im, h2_im] at him_eq
    have hi_cast : ((-(g1Pow L).2 : ℤ) : ℝ) = ((-(g2Pow L).2 : ℤ) : ℝ) := by push_cast; exact him_eq.symm
    exact h24_ne ⟨by exact_mod_cast hre_eq.symm, by exact_mod_cast hi_cast⟩
  · exfalso; rw [betaOrder8_mk4, betaOrder8_mk3, h4_im, h3_im] at him_eq
    have : (2 : ℤ) * (g2Pow L).2 = 0 := by exact_mod_cast (show (2 : ℝ) * ((g2Pow L).2 : ℝ) = 0 by linarith)
    omega

lemma not_isTameClass_order8_at_period (L : ℕ) (hLpos : 0 < L) :
    ∃ (β : Fin 5 → ℂ) (Q : Fin 5 → ℂ[X]),
      IsClassForm (listRecurrence aWit8 initWit8) L 0 β Q ∧ ¬ IsTameClass β Q := by
  have hL_ge1 : 1 ≤ L := hLpos
  let β : Fin 5 → ℂ := betaOrder8 L
  let Q : Fin 5 → ℂ[X] := polyOrder8 L
  have hLC_ne : (65 * (L : ℂ)) ≠ 0 :=
    mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr (by omega))
  have hNormβ : ∀ i : Fin 5, ‖β i‖ = (65 : ℝ) ^ L := by
    intro i
    fin_cases i <;>
      simp [β, betaOrder8, norm_pow, norm_gamma1C, norm_gamma1BarC, norm_gamma2C, norm_gamma2BarC]
  have hDegQ0 : (Q 0).natDegree = 1 := by
    dsimp [Q, polyOrder8]; exact Polynomial.natDegree_linear hLC_ne
  have hDegQ1 : (Q 1).natDegree = 1 := by
    have hc : (-(65 * (L : ℂ)) / 2) ≠ 0 := div_ne_zero (neg_ne_zero.mpr hLC_ne) two_ne_zero
    dsimp [Q, polyOrder8]; exact Polynomial.natDegree_linear hc
  have hDegQ2 : (Q 2).natDegree = 1 := by
    have hc : (-(65 * (L : ℂ)) / 2) ≠ 0 := div_ne_zero (neg_ne_zero.mpr hLC_ne) two_ne_zero
    dsimp [Q, polyOrder8]; exact Polynomial.natDegree_linear hc
  have hDegQ3 : (Q 3).natDegree = 0 := by
    dsimp [Q, polyOrder8]; exact Polynomial.natDegree_C _
  have hDegQ4 : (Q 4).natDegree = 0 := by
    dsimp [Q, polyOrder8]; exact Polynomial.natDegree_C _
  refine ⟨β, Q, ?_, ?_⟩
  · -- Part A: IsClassForm (listRecurrence aWit8 initWit8) L 0 β Q
    refine ⟨order8_roots_injective L hL_ge1, ?_, ?_, ?_⟩
    · intro i h0
      have := hNormβ i
      rw [h0, norm_zero] at this
      linarith [show (0 : ℝ) < (65 : ℝ) ^ L by positivity]
    · intro i
      have hc : (-(65 * (L : ℂ)) / 2) ≠ 0 := div_ne_zero (neg_ne_zero.mpr hLC_ne) two_ne_zero
      fin_cases i
      · intro h0
        have hd := Polynomial.natDegree_linear (b := (-1 : ℂ)) hLC_ne
        dsimp only [Q] at h0; rw [polyOrder8_mk0] at h0
        rw [h0] at hd; simp at hd
      · intro h0
        have hd := Polynomial.natDegree_linear (b := (-Complex.I / 2 : ℂ)) hc
        dsimp only [Q] at h0; rw [polyOrder8_mk1] at h0
        rw [h0] at hd; simp at hd
      · intro h0
        have hd := Polynomial.natDegree_linear (b := (Complex.I / 2 : ℂ)) hc
        dsimp only [Q] at h0; rw [polyOrder8_mk2] at h0
        rw [h0] at hd; simp at hd
      · dsimp only [Q]; rw [polyOrder8_mk3]; exact Polynomial.C_ne_zero.mpr (by norm_num)
      · dsimp only [Q]; rw [polyOrder8_mk4]; exact Polynomial.C_ne_zero.mpr (by norm_num)
    · intro m
      rw [Nat.add_zero, listRecurrence_eq_uClosed8]
      unfold uClosed8 expPolySum
      rw [Fin.sum_univ_five]
      dsimp [β, Q, betaOrder8, polyOrder8]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, ← pow_mul]
      have hdivI : ∀ z w : ℂ,
          (z - w) / (2 * Complex.I) = (-Complex.I / 2) * z + (Complex.I / 2) * w := by
        intro z w
        have h2I : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
        rw [div_eq_iff h2I]
        calc
          z - w = (-1 : ℂ) * (-(z - w)) := by ring
          _ = Complex.I ^ 2 * (-(z - w)) := by rw [Complex.I_sq]
          _ = ((-Complex.I / 2) * z + (Complex.I / 2) * w) * (2 * Complex.I) := by ring
      push_cast
      rw [(g1Pow_to_complex (L * m)).1, (g1Pow_to_complex (L * m)).2, g2Pow_to_complex_re (L * m), hdivI]
      ring
  · -- Part B: ¬ IsTameClass β Q
    intro hTame
    have hNormNN : ∀ i : Fin 5, ‖β i‖₊ = ‖β 0‖₊ := by
      intro i
      rw [← NNReal.coe_inj, coe_nnNorm, coe_nnNorm, hNormβ i, hNormβ 0]
    have hDomMod : dominantModulus β = (65 : ℝ) ^ L := by
      unfold dominantModulus
      have hSup : (Finset.univ.sup fun i : Fin 5 => ‖β i‖₊) = ‖β 0‖₊ := by
        apply le_antisymm
        · apply Finset.sup_le; intro i _; rw [hNormNN i]
        · exact Finset.le_sup (f := fun i : Fin 5 => ‖β i‖₊) (Finset.mem_univ (0 : Fin 5))
      rw [hSup, coe_nnNorm, hNormβ 0]
    have hDomIdx : dominantIndices β = Finset.univ := by
      ext i
      simp [dominantIndices, hDomMod, hNormβ i]
    have hDomCount : dominantCount β Q = 8 := by
      unfold dominantCount
      rw [hDomIdx, Fin.sum_univ_five, hDegQ0, hDegQ1, hDegQ2, hDegQ3, hDegQ4]
    have hDomDeg : dominantDegree β Q = 1 := by
      unfold dominantDegree
      rw [hDomIdx]
      apply le_antisymm
      · apply Finset.sup_le
        intro i _
        have hc : (-(65 * (L : ℂ)) / 2) ≠ 0 := div_ne_zero (neg_ne_zero.mpr hLC_ne) two_ne_zero
        fin_cases i
        · dsimp only [Q]; rw [polyOrder8_mk0, Polynomial.natDegree_linear hLC_ne]
        · dsimp only [Q]; rw [polyOrder8_mk1, Polynomial.natDegree_linear hc]
        · dsimp only [Q]; rw [polyOrder8_mk2, Polynomial.natDegree_linear hc]
        · dsimp only [Q]; rw [polyOrder8_mk3, Polynomial.natDegree_C]; omega
        · dsimp only [Q]; rw [polyOrder8_mk4, Polynomial.natDegree_C]; omega
      · have hle := Finset.le_sup (f := fun i : Fin 5 => (Q i).natDegree) (Finset.mem_univ (0 : Fin 5))
        rwa [hDegQ0] at hle
    let l1 : ℂ := w1C ^ L
    let l2 : ℂ := w2C ^ L
    have hl1_norm : ‖l1‖ = 1 := by dsimp [l1]; rw [norm_pow, norm_w1C, one_pow]
    have hl2_norm : ‖l2‖ = 1 := by dsimp [l2]; rw [norm_pow, norm_w2C, one_pow]
    have hγ1 : gamma1C ^ L = ((65 : ℂ) ^ L) * l1 := by dsimp [l1]; rw [gamma1C_eq_65_mul_w1C, mul_pow]
    have hγ1b : gamma1BarC ^ L = ((65 : ℂ) ^ L) * starRingEnd ℂ l1 := by
      dsimp [l1]; rw [gamma1BarC_eq_conj, gamma1C_eq_65_mul_w1C, map_mul, map_ofNat, mul_pow, ← map_pow]
    have hγ2 : gamma2C ^ L = ((65 : ℂ) ^ L) * l2 := by dsimp [l2]; rw [gamma2C_eq_65_mul_w2C, mul_pow]
    have hγ2b : gamma2BarC ^ L = ((65 : ℂ) ^ L) * starRingEnd ℂ l2 := by
      dsimp [l2]; rw [gamma2BarC_eq_conj, gamma2C_eq_65_mul_w2C, map_mul, map_ofNat, mul_pow, ← map_pow]
    have h65R : (65 : ℂ) = ((65 : ℝ) : ℂ) := by norm_num
    have h2R : (2 : ℂ) = ((2 : ℝ) : ℂ) := by norm_num
    have hLR : (L : ℂ) = ((L : ℝ) : ℂ) := by push_cast; rfl
    have hDomPart : ∀ (x : ℝ) (m : ℕ),
        dominantPart β Q x m =
          ((65 : ℝ) ^ L) ^ m *
            ((65 * (L : ℝ) * x) * (1 - (l1 ^ m).re) + (l1 ^ m).im - (1 - (l2 ^ m).re)) := by
      intro x m
      unfold dominantPart
      rw [hDomIdx, Fin.sum_univ_five]
      dsimp [β, Q, betaOrder8, polyOrder8]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        hγ1, hγ1b, hγ2, hγ2b, mul_pow, ← map_pow]
      have h65pow : ((65 : ℂ) ^ L) ^ m = ((((65 : ℝ) ^ L) ^ m : ℝ) : ℂ) := by push_cast; rfl
      rw [h65pow, h65R, h2R, hLR]
      simp only [← Complex.ofReal_mul, ← Complex.ofReal_neg, ← Complex.ofReal_div,
        Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im,
        Complex.div_ofReal_re, Complex.div_ofReal_im, Complex.neg_re, Complex.neg_im,
        Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im,
        Complex.conj_re, Complex.conj_im]
      ring
    have hNotOsc : ¬ IsOscillatingClass β Q := by
      rintro ⟨m, hm⟩
      have hc0 : (Q 0).coeff 1 = 65 * (L : ℂ) := by simp [Q, polyOrder8, Polynomial.coeff_one]
      have hc1 : (Q 1).coeff 1 = -(65 * (L : ℂ)) / 2 := by simp [Q, polyOrder8]
      have hc2 : (Q 2).coeff 1 = -(65 * (L : ℂ)) / 2 := by simp [Q, polyOrder8]
      have hc3 : (Q 3).coeff 1 = 0 := by simp [Q, polyOrder8]
      have hc4 : (Q 4).coeff 1 = 0 := by simp [Q, polyOrder8]
      have hLeadEq : dominantLead β Q m =
          ((65 : ℝ) ^ L) ^ m * (65 * (L : ℝ) * (1 - (l1 ^ m).re)) := by
        unfold dominantLead
        rw [hDomIdx, hDomDeg, Fin.sum_univ_five, hc0, hc1, hc2, hc3, hc4]
        dsimp [β, betaOrder8]
        simp only [zero_mul, hγ1, hγ1b, mul_pow, ← map_pow]
        have h65pow : ((65 : ℂ) ^ L) ^ m = ((((65 : ℝ) ^ L) ^ m : ℝ) : ℂ) := by push_cast; rfl
        rw [h65pow, h65R, h2R, hLR]
        simp only [← Complex.ofReal_mul, ← Complex.ofReal_neg, ← Complex.ofReal_div,
          Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.conj_re, Complex.zero_re]
        ring
      rw [hLeadEq] at hm
      have hReLe1 : (l1 ^ m).re ≤ 1 :=
        (unit_re_im_bounds (l1 ^ m) (by rw [norm_pow, hl1_norm, one_pow])).2.1
      have hSubNonneg : 0 ≤ 1 - (l1 ^ m).re := by linarith
      have hNonneg : 0 ≤ (((65 : ℝ) ^ L) ^ m * (65 * (L : ℝ) * (1 - (l1 ^ m).re))) := by positivity
      linarith
    have hNotStable : ¬ IsStableClass β Q := by
      rintro ⟨X, hX⟩
      let x : ℝ := max X 0
      have hxX : X ≤ x := le_max_left X 0
      have hx0 : 0 ≤ x := le_max_right X 0
      have hl1ImNe : ∀ k : ℕ, 1 ≤ k → (l1 ^ k).im ≠ 0 := by
        intro k hk
        have hLk : 1 ≤ L * k := Nat.mul_pos hLpos hk
        have hw : l1 ^ k = gamma1C ^ (L * k) / (65 : ℂ) ^ (L * k) := by
          dsimp [l1]
          rw [← pow_mul, gamma1C_eq_65_mul_w1C, mul_pow,
            mul_div_cancel_left₀ _ (pow_ne_zero _ (by norm_num))]
        have hcast : ((65 : ℂ) ^ (L * k)) = (((65 : ℝ) ^ (L * k) : ℝ) : ℂ) := by push_cast; rfl
        rw [hw, hcast, Complex.div_ofReal_im, (g1Pow_pow_re_im (L * k)).2]
        exact div_ne_zero (Int.cast_ne_zero.mpr (g1Pow_im_ne_zero hLk)) (by positivity)
      obtain ⟨m, hmNeg⟩ :=
        exists_neg_bracket_unit_circle l1 hl1_norm hl1ImNe (65 * (L : ℝ) * x) (by positivity)
      have hl2_re_le1 : (l2 ^ m).re ≤ 1 :=
        (unit_re_im_bounds (l2 ^ m) (by rw [norm_pow, hl2_norm, one_pow])).2.1
      have hInnerNeg :
          (65 * (L : ℝ) * x) * (1 - (l1 ^ m).re) + (l1 ^ m).im - (1 - (l2 ^ m).re) < 0 := by
        linarith
      have hStabM := hX x hxX m
      rw [hDomPart] at hStabM
      have hPosFactor : 0 < ((65 : ℝ) ^ L) ^ m := by positivity
      linarith [mul_neg_of_pos_of_neg hPosFactor hInnerNeg]
    rcases hTame with hS | hO | hC5 | hC7 | ⟨hC6, _⟩
    · exact hNotStable hS
    · exact hNotOsc hO
    · omega
    · omega
    · omega

/-- **Theorem 1 (`exists_order8_recList_not_classesSatisfy_isTameClass`):**
There exists a non-degenerate Order-8 integer linear recurrence (`a.length = 8`, `dominantCount = 8`
over hypotenuse `R = 65`) escaping `ClassesSatisfy (fun _ β Q => IsTameClass β Q) 8`. -/
theorem exists_order8_recList_not_classesSatisfy_isTameClass :
    ∃ a init : List ℤ,
      IsRecList a init ∧
      a.length = 8 ∧
      ¬ ClassesSatisfy (fun _ β Q => IsTameClass β Q) a.length (listRecurrence a init) := by
  refine ⟨aWit8, initWit8, isRecList_aWit8, by decide, ?_⟩
  intro hCS
  have hLen : aWit8.length = 8 := by decide
  rw [hLen] at hCS
  have hLpos : 0 < skolemPeriod 8 := Nat.factorial_pos _
  obtain ⟨β, Q, hCF, hNotTame⟩ := not_isTameClass_order8_at_period (skolemPeriod 8) hLpos
  exact hNotTame (hCS 0 hLpos 5 β Q hCF (by decide))

/-! ## 4. Unconditional Mixed-Degree Multi-Frequency Threshold Collapse (`2β ∉ ℤα + ℤ`) -/

/-- Self-contained continued-fraction convergent state for an irrational `α : ℝ`. -/
structure CFConv (α : ℝ) where
  pPrev : ℤ
  qPrev : ℕ
  p : ℤ
  q : ℕ
  yNext : ℝ
  hq : 1 ≤ q
  hy : 1 < yNext
  hy_irrat : Irrational yNext
  hdet_sq : (p * (qPrev : ℤ) - (q : ℤ) * pPrev) * (p * (qPrev : ℤ) - (q : ℤ) * pPrev) = 1
  hmob : (yNext * (q : ℝ) + (qPrev : ℝ)) * α = yNext * (p : ℝ) + (pPrev : ℝ)

private lemma irrat_sub_int {y : ℝ} (hy : Irrational y) (a : ℤ) : Irrational (y - (a : ℝ)) := by
  rw [irrational_iff_ne_rational]
  intro p q hq hEq
  have hqr : (q : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hq
  have hy_rat : y = ((p + a * q : ℤ) : ℝ) / (q : ℝ) := by
    push_cast
    rw [eq_div_iff hqr] at hEq ⊢
    linarith
  exact hy.ne_rational (p + a * q) q hy_rat

private lemma irrat_inv_of_irrat {x : ℝ} (hx : Irrational x) : Irrational (1 / x) := by
  rw [irrational_iff_ne_rational]
  intro p q hq hEq
  have hx0 : x ≠ 0 := hx.ne_zero
  have hqr : (q : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hq
  have hp0 : p ≠ 0 := by
    intro hp
    subst hp
    simp at hEq
    exact hx0 hEq
  have hpr : (p : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hp0
  have hx_rat : x = (q : ℝ) / (p : ℝ) := by
    have hmul : (q : ℝ) = x * (p : ℝ) := by
      have h1 := (div_eq_div_iff hx0 hqr).mp hEq
      linarith
    exact (eq_div_iff hpr).mpr hmul.symm
  exact hx.ne_rational q p hx_rat

def cfInit (α : ℝ) (hα : Irrational α) : CFConv α :=
  let a0 : ℤ := ⌊α⌋
  have hsub_irrat : Irrational (α - (a0 : ℝ)) := irrat_sub_int hα a0
  have hne : α - (a0 : ℝ) ≠ 0 := hsub_irrat.ne_zero
  have hpos : 0 < α - (a0 : ℝ) :=
    lt_of_le_of_ne (sub_nonneg.mpr (Int.floor_le α)) hne.symm
  have hlt1 : α - (a0 : ℝ) < 1 := by linarith [Int.lt_floor_add_one α]
  { pPrev := 1
    qPrev := 0
    p := a0
    q := 1
    yNext := 1 / (α - (a0 : ℝ))
    hq := le_rfl
    hy := (one_lt_div hpos).mpr hlt1
    hy_irrat := irrat_inv_of_irrat hsub_irrat
    hdet_sq := by ring
    hmob := by
      simp only [Nat.cast_one, Nat.cast_zero, Int.cast_one, mul_one, add_zero]
      field_simp [hne]
      ring }

def cfNext {α : ℝ} (s : CFConv α) : CFConv α :=
  let a : ℤ := ⌊s.yNext⌋
  have ha_ge1 : (1 : ℤ) ≤ a := Int.le_floor.mpr (by push_cast; exact s.hy.le)
  have ha_nat_eq : ((Int.toNat a : ℕ) : ℤ) = a := Int.toNat_of_nonneg (by omega)
  let aNat : ℕ := Int.toNat a
  have haNat_ge1 : 1 ≤ aNat := by omega
  have hsub_irrat : Irrational (s.yNext - (a : ℝ)) := irrat_sub_int s.hy_irrat a
  have hne : s.yNext - (a : ℝ) ≠ 0 := hsub_irrat.ne_zero
  have hpos : 0 < s.yNext - (a : ℝ) :=
    lt_of_le_of_ne (sub_nonneg.mpr (Int.floor_le s.yNext)) hne.symm
  have hlt1 : s.yNext - (a : ℝ) < 1 := by linarith [Int.lt_floor_add_one s.yNext]
  { pPrev := s.p
    qPrev := s.q
    p := a * s.p + s.pPrev
    q := aNat * s.q + s.qPrev
    yNext := 1 / (s.yNext - (a : ℝ))
    hq := by have := s.hq; nlinarith
    hy := (one_lt_div hpos).mpr hlt1
    hy_irrat := irrat_inv_of_irrat hsub_irrat
    hdet_sq := by
      have ha_cast : (aNat : ℤ) = a := ha_nat_eq
      push_cast
      rw [ha_cast]
      have h1 : ((a * s.p + s.pPrev) * (s.q : ℤ) - (a * (s.q : ℤ) + (s.qPrev : ℤ)) * s.p) *
          ((a * s.p + s.pPrev) * (s.q : ℤ) - (a * (s.q : ℤ) + (s.qPrev : ℤ)) * s.p) =
          (s.p * (s.qPrev : ℤ) - (s.q : ℤ) * s.pPrev) *
            (s.p * (s.qPrev : ℤ) - (s.q : ℤ) * s.pPrev) := by ring
      rw [h1, s.hdet_sq]
    hmob := by
      have ha_real : (aNat : ℝ) = (a : ℝ) := by exact_mod_cast ha_nat_eq
      push_cast
      rw [ha_real]
      have hmob_prev := s.hmob
      have hy2 : (1 / (s.yNext - (a : ℝ))) * ((a : ℝ) * (s.q : ℝ) + (s.qPrev : ℝ)) + (s.q : ℝ) =
          (1 / (s.yNext - (a : ℝ))) * (s.yNext * (s.q : ℝ) + (s.qPrev : ℝ)) := by
        field_simp [hne]; ring
      have hp2 : (1 / (s.yNext - (a : ℝ))) * ((a : ℝ) * (s.p : ℝ) + (s.pPrev : ℝ)) + (s.p : ℝ) =
          (1 / (s.yNext - (a : ℝ))) * (s.yNext * (s.p : ℝ) + (s.pPrev : ℝ)) := by
        field_simp [hne]; ring
      rw [hy2, hp2, mul_assoc, hmob_prev] }

def cfSeq (α : ℝ) (hα : Irrational α) : ℕ → CFConv α
  | 0 => cfInit α hα
  | k + 1 => cfNext (cfSeq α hα k)

lemma cfSeq_step_rel (α : ℝ) (hα : Irrational α) (k : ℕ) :
    (cfSeq α hα (k + 1)).qPrev = (cfSeq α hα k).q ∧
    (cfSeq α hα (k + 1)).pPrev = (cfSeq α hα k).p ∧
    (cfSeq α hα k).q + (cfSeq α hα k).qPrev ≤ (cfSeq α hα (k + 1)).q ∧
    |(cfSeq α hα k).q * α - (cfSeq α hα k).p| < 1 / ((cfSeq α hα (k + 1)).q : ℝ) := by
  let s := cfSeq α hα k
  change (cfNext s).qPrev = s.q ∧ (cfNext s).pPrev = s.p ∧
    s.q + s.qPrev ≤ (cfNext s).q ∧ |(s.q : ℝ) * α - (s.p : ℝ)| < 1 / ((cfNext s).q : ℝ)
  let a : ℤ := ⌊s.yNext⌋
  have ha_ge1 : (1 : ℤ) ≤ a := Int.le_floor.mpr (by push_cast; exact s.hy.le)
  have ha_nat_eq : ((Int.toNat a : ℕ) : ℤ) = a := Int.toNat_of_nonneg (by omega)
  have haNat_ge1 : 1 ≤ Int.toNat a := by omega
  have hq_next : (cfNext s).q = Int.toNat a * s.q + s.qPrev := rfl
  have hq_le : s.q + s.qPrev ≤ (cfNext s).q := by
    rw [hq_next]
    nlinarith [s.hq]
  refine ⟨rfl, rfl, hq_le, ?_⟩
  have hden_gt : ((cfNext s).q : ℝ) < s.yNext * (s.q : ℝ) + (s.qPrev : ℝ) := by
    rw [hq_next]
    push_cast
    have ha_real : ((Int.toNat a : ℕ) : ℝ) = (a : ℝ) := by exact_mod_cast ha_nat_eq
    rw [ha_real]
    have hlt_y : (a : ℝ) < s.yNext :=
      lt_of_le_of_ne (Int.floor_le s.yNext) (fun h => (irrat_sub_int s.hy_irrat a).ne_zero (by linarith))
    have hsq_pos : (0 : ℝ) < (s.q : ℝ) := Nat.cast_pos.mpr (by have := s.hq; omega)
    nlinarith
  have hqn_pos : (0 : ℝ) < ((cfNext s).q : ℝ) := Nat.cast_pos.mpr (by have := s.hq; omega)
  have hden_pos : 0 < s.yNext * (s.q : ℝ) + (s.qPrev : ℝ) := lt_trans hqn_pos hden_gt
  have hcross : (s.yNext * (s.q : ℝ) + (s.qPrev : ℝ)) * ((s.q : ℝ) * α - (s.p : ℝ)) =
      -((s.p : ℝ) * (s.qPrev : ℝ) - (s.q : ℝ) * (s.pPrev : ℝ)) := by
    have hm := s.hmob
    calc
      (s.yNext * (s.q : ℝ) + (s.qPrev : ℝ)) * ((s.q : ℝ) * α - (s.p : ℝ))
          = (s.q : ℝ) * ((s.yNext * (s.q : ℝ) + (s.qPrev : ℝ)) * α) -
              (s.yNext * (s.q : ℝ) + (s.qPrev : ℝ)) * (s.p : ℝ) := by ring
      _ = (s.q : ℝ) * (s.yNext * (s.p : ℝ) + (s.pPrev : ℝ)) -
            (s.yNext * (s.q : ℝ) + (s.qPrev : ℝ)) * (s.p : ℝ) := by rw [hm]
      _ = -((s.p : ℝ) * (s.qPrev : ℝ) - (s.q : ℝ) * (s.pPrev : ℝ)) := by ring
  have habs_det : |(s.p : ℝ) * (s.qPrev : ℝ) - (s.q : ℝ) * (s.pPrev : ℝ)| = 1 := by
    have hsq_int := s.hdet_sq
    have hsq_real : ((s.p : ℝ) * (s.qPrev : ℝ) - (s.q : ℝ) * (s.pPrev : ℝ)) ^ 2 = 1 := by
      have hc : (((s.p * (s.qPrev : ℤ) - (s.q : ℤ) * s.pPrev) *
          (s.p * (s.qPrev : ℤ) - (s.q : ℤ) * s.pPrev) : ℤ) : ℝ) = (1 : ℝ) := by
        exact_mod_cast hsq_int
      push_cast at hc
      nlinarith
    exact (sq_eq_one_iff.mp (by rw [sq_abs]; exact hsq_real)).resolve_right (by linarith [abs_nonneg ((s.p : ℝ) * (s.qPrev : ℝ) - (s.q : ℝ) * (s.pPrev : ℝ))])
  have habs_prod : (s.yNext * (s.q : ℝ) + (s.qPrev : ℝ)) * |(s.q : ℝ) * α - (s.p : ℝ)| = 1 := by
    have h1 := congr_arg abs hcross
    rw [abs_mul, abs_of_pos hden_pos, abs_neg, habs_det] at h1
    exact h1
  rw [lt_div_iff₀ hqn_pos]
  calc
    |(s.q : ℝ) * α - (s.p : ℝ)| * ((cfNext s).q : ℝ)
        < |(s.q : ℝ) * α - (s.p : ℝ)| * (s.yNext * (s.q : ℝ) + (s.qPrev : ℝ)) := by
          have herr_pos : 0 < |(s.q : ℝ) * α - (s.p : ℝ)| := by
            by_contra hle
            have h0 : |(s.q : ℝ) * α - (s.p : ℝ)| = 0 := le_antisymm (not_lt.mp hle) (abs_nonneg _)
            rw [h0, mul_zero] at habs_prod
            norm_num at habs_prod
          exact mul_lt_mul_of_pos_left hden_gt herr_pos
    _ = 1 := by rw [mul_comm]; exact habs_prod

lemma cfSeq_q_two_step (α : ℝ) (hα : Irrational α) (k : ℕ) :
    2 * (cfSeq α hα k).q ≤ (cfSeq α hα (k + 2)).q := by
  have h1 := (cfSeq_step_rel α hα k).2.2.1
  have h2 := (cfSeq_step_rel α hα (k + 1)).2.2.1
  have hqp := (cfSeq_step_rel α hα k).1
  rw [hqp] at h2
  linarith

lemma cfSeq_q_pow_lower (α : ℝ) (hα : Irrational α) :
    ∀ m : ℕ, 2 ^ m ≤ (cfSeq α hα (2 * m)).q
  | 0 => (cfSeq α hα 0).hq
  | m + 1 => by
      have ih := cfSeq_q_pow_lower α hα m
      have h2 := cfSeq_q_two_step α hα (2 * m)
      have heq : 2 * (m + 1) = 2 * m + 2 := by omega
      rw [heq, pow_succ']
      linarith

lemma cfSeq_q_mono (α : ℝ) (hα : Irrational α) :
    ∀ {i j : ℕ}, i ≤ j → (cfSeq α hα i).q ≤ (cfSeq α hα j).q := by
  intro i j hij
  induction hij with
  | refl => exact le_rfl
  | @step m _ ih =>
      have hstep := (cfSeq_step_rel α hα m).2.2.1
      linarith

lemma cfSeq_q_tendsto_atTop (α : ℝ) (hα : Irrational α) :
    ∀ B_nat : ℕ, ∃ K : ℕ, ∀ k ≥ K, B_nat ≤ (cfSeq α hα k).q := by
  intro B_nat
  refine ⟨2 * B_nat, fun k hk => ?_⟩
  have hpow : B_nat ≤ 2 ^ B_nat := Nat.le_of_lt (Nat.lt_two_pow_self)
  have hq2 := cfSeq_q_pow_lower α hα B_nat
  have hmono := cfSeq_q_mono α hα hk
  omega

lemma cfSeq_sum_inv_q_le (α : ℝ) (hα : Irrational α) (k : ℕ) :
    ∀ m : ℕ,
      (∑ j ∈ Finset.range (m + 1), (1 : ℝ) / ((cfSeq α hα (k + j)).q : ℝ)) ≤
        4 / ((cfSeq α hα k).q : ℝ) := by
  -- Geometric bound (cfSeq (k + j)).q ≥ 2^(j / 2) * (cfSeq k).q
  have hgeom : ∀ j : ℕ,
      2 ^ (j / 2) * (cfSeq α hα k).q ≤ (cfSeq α hα (k + j)).q := by
    intro j
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      rcases j with _ | _ | j'
      · simp
      · simp
        exact cfSeq_q_mono α hα (Nat.le_succ k)
      · have ih' := ih j' (by omega)
        have h2 := cfSeq_q_two_step α hα (k + j')
        have hdiv : (j' + 2) / 2 = j' / 2 + 1 := Nat.add_div_right j' (by decide)
        have hk_add : k + (j' + 2) = (k + j') + 2 := by omega
        rw [hdiv, pow_succ', hk_add]
        nlinarith
  have hqk_pos : (0 : ℝ) < ((cfSeq α hα k).q : ℝ) :=
    Nat.cast_pos.mpr (by have := (cfSeq α hα k).hq; omega)
  -- Sum of 1 / 2^(j / 2) for j = 0 .. 2*t - 1 equals 4 - 4 * (1 / 2)^t
  have hsum_even : ∀ t : ℕ,
      (∑ j ∈ Finset.range (2 * t), ((1 / 2 : ℝ) ^ (j / 2))) = 4 - 4 * (1 / 2 : ℝ) ^ t := by
    intro t
    induction t with
    | zero => norm_num
    | succ t ih =>
      have h2t : 2 * (t + 1) = (2 * t + 1) + 1 := by omega
      rw [h2t, Finset.sum_range_succ, Finset.sum_range_succ, ih]
      have hd1 : (2 * t) / 2 = t := by omega
      have hd2 : (2 * t + 1) / 2 = t := by omega
      rw [hd1, hd2, pow_succ]
      ring
  intro m
  calc
    (∑ j ∈ Finset.range (m + 1), (1 : ℝ) / ((cfSeq α hα (k + j)).q : ℝ))
        ≤ ∑ j ∈ Finset.range (m + 1),
            ((1 / ((cfSeq α hα k).q : ℝ)) * ((1 / 2 : ℝ) ^ (j / 2))) := by
          refine Finset.sum_le_sum fun j _ => ?_
          have hgj : ((2 ^ (j / 2) * (cfSeq α hα k).q : ℕ) : ℝ) ≤ ((cfSeq α hα (k + j)).q : ℝ) := by
            exact_mod_cast hgeom j
          have hp_pos : (0 : ℝ) < ((2 ^ (j / 2) * (cfSeq α hα k).q : ℕ) : ℝ) := by
            push_cast; positivity
          have hle := one_div_le_one_div_of_le hp_pos hgj
          have hrhs : (1 : ℝ) / ((2 ^ (j / 2) * (cfSeq α hα k).q : ℕ) : ℝ) =
              (1 / ((cfSeq α hα k).q : ℝ)) * ((1 / 2 : ℝ) ^ (j / 2)) := by
            push_cast
            rw [one_div_pow]
            field_simp [hqk_pos.ne']
          rwa [hrhs] at hle
    _ = (1 / ((cfSeq α hα k).q : ℝ)) * ∑ j ∈ Finset.range (m + 1), ((1 / 2 : ℝ) ^ (j / 2)) := by
          rw [← Finset.mul_sum]
    _ ≤ (1 / ((cfSeq α hα k).q : ℝ)) * 4 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hsub : ∑ j ∈ Finset.range (m + 1), ((1 / 2 : ℝ) ^ (j / 2)) ≤
              ∑ j ∈ Finset.range (2 * (m + 1)), ((1 / 2 : ℝ) ^ (j / 2)) :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.range_mono (by omega)) (fun _ _ _ => by positivity)
          rw [hsum_even (m + 1)] at hsub
          have hnn : (0 : ℝ) ≤ 4 * (1 / 2 : ℝ) ^ (m + 1) := by positivity
          linarith
    _ = 4 / ((cfSeq α hα k).q : ℝ) := by ring

private lemma one_sub_cos_two_pi_le (x : ℝ) (m : ℤ) :
    1 - Real.cos (2 * Real.pi * x) ≤ 2 * Real.pi ^ 2 * (x - (m : ℝ)) ^ 2 := by
  have hang : 2 * Real.pi * x = 2 * Real.pi * (x - (m : ℝ)) + (m : ℝ) * (2 * Real.pi) := by ring
  rw [hang, Real.cos_add_int_mul_two_pi]
  have hc := Real.one_sub_sq_div_two_le_cos (x := 2 * Real.pi * (x - (m : ℝ)))
  nlinarith

private lemma sin_two_pi_le_neg_half_on_five_eighths {y : ℝ} (hy1 : 5 / 8 ≤ y) (hy2 : y ≤ 7 / 8) :
    Real.sin (2 * Real.pi * y) ≤ - (1 / 2 : ℝ) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hang : 2 * Real.pi * y = 2 * Real.pi * (y - 1 / 2) + Real.pi := by ring
  rw [hang, Real.sin_add_pi]
  suffices (1 / 2 : ℝ) ≤ Real.sin (2 * Real.pi * (y - 1 / 2)) by linarith
  set θ : ℝ := 2 * Real.pi * (y - 1 / 2)
  have hθ_lo : Real.pi / 4 ≤ θ := by dsimp [θ]; nlinarith
  have hθ_hi : θ ≤ 3 * Real.pi / 4 := by dsimp [θ]; nlinarith
  rcases le_or_gt θ (Real.pi / 2) with hle | hgt
  · have hj := Real.mul_le_sin (by linarith : 0 ≤ θ) hle
    have h1 : (1 / 2 : ℝ) ≤ 2 / Real.pi * θ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hpi]
      linarith
    linarith
  · rw [← Real.sin_pi_sub]
    have hj := Real.mul_le_sin (by linarith : 0 ≤ Real.pi - θ) (by linarith : Real.pi - θ ≤ Real.pi / 2)
    have h1 : (1 / 2 : ℝ) ≤ 2 / Real.pi * (Real.pi - θ) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hpi]
      linarith
    linarith

/-- Uniform negative-sine stepping lemma: whenever `δ ≤ |x| ≤ 1 / 2 - δ` (`0 < δ ≤ 1 / 8`), there
exists an integer multiplier `1 ≤ t ≤ 2 * ⌊1 / δ⌋₊ + 6` with `sin(2π * t * x) ≤ - sin(2π * δ)`
(and in fact `≤ - min (1 / 2) (4 * δ)`). -/
private lemma exists_mult_sin_two_pi_neg {x δ : ℝ} (hδ0 : 0 < δ) (hδ8 : δ ≤ 1 / 8)
    (hlo : δ ≤ |x|) (hhi : |x| ≤ 1 / 2 - δ) :
    ∃ t : ℕ, 1 ≤ t ∧ t ≤ 2 * ⌊1 / δ⌋₊ + 6 ∧ Real.sin (2 * Real.pi * (t : ℝ) * x) ≤ - (4 * δ) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have h4δ_le_half : 4 * δ ≤ 1 / 2 := by linarith
  rcases lt_or_ge x 0 with hx_neg | hx_nonneg
  · -- x < 0: t = 1 works directly via Jordan's inequality on -x ∈ [δ, 1/2 - δ]
    have hnx_lo : δ ≤ -x := by rwa [abs_of_neg hx_neg] at hlo
    have hnx_hi : -x ≤ 1 / 2 - δ := by rwa [abs_of_neg hx_neg] at hhi
    refine ⟨1, le_rfl, by omega, ?_⟩
    have hang : 2 * Real.pi * ((1 : ℕ) : ℝ) * x = -(2 * Real.pi * (-x)) := by push_cast; ring
    rw [hang, Real.sin_neg]
    rcases le_or_gt (-x) (1 / 4) with hq1 | hq2
    · have hj := Real.mul_le_sin (by nlinarith : 0 ≤ 2 * Real.pi * (-x)) (by nlinarith)
      have hsimp : 2 / Real.pi * (2 * Real.pi * (-x)) = 4 * (-x) := by field_simp [hpi.ne']; ring
      linarith
    · rw [← Real.sin_pi_sub]
      have hj := Real.mul_le_sin (by nlinarith : 0 ≤ Real.pi - 2 * Real.pi * (-x)) (by nlinarith)
      have hsimp : 2 / Real.pi * (Real.pi - 2 * Real.pi * (-x)) = 4 * (1 / 2 - (-x)) := by
        field_simp [hpi.ne']; ring
      linarith
  · -- x ≥ 0: δ ≤ x ≤ 1/2 - δ
    have hx_lo : δ ≤ x := by rwa [abs_of_nonneg hx_nonneg] at hlo
    have hx_hi : x ≤ 1 / 2 - δ := by rwa [abs_of_nonneg hx_nonneg] at hhi
    have hx_pos : 0 < x := lt_of_lt_of_le hδ0 hx_lo
    rcases le_or_gt x (1 / 4) with hquarter | hgt_quarter
    · -- δ ≤ x ≤ 1/4: step size ≤ 1/4 hits [5/8, 7/8] at t = ⌊(5/8)/x⌋₊ + 1
      let t : ℕ := ⌊(5 / 8 : ℝ) / x⌋₊ + 1
      have ht_le : t ≤ 2 * ⌊1 / δ⌋₊ + 6 := by
        have hdiv_le : (5 / 8 : ℝ) / x ≤ 1 / δ := by
          calc
            (5 / 8 : ℝ) / x ≤ 1 / x := div_le_div_of_nonneg_right (by norm_num) hx_pos.le
            _ ≤ 1 / δ := one_div_le_one_div_of_le hδ0 hx_lo
        have hfl_le : ⌊(5 / 8 : ℝ) / x⌋₊ ≤ ⌊1 / δ⌋₊ := Nat.floor_mono hdiv_le
        dsimp [t]; omega
      have hfl1 : ((⌊(5 / 8 : ℝ) / x⌋₊ : ℕ) : ℝ) ≤ (5 / 8 : ℝ) / x :=
        Nat.floor_le (by positivity)
      have hfl2 : (5 / 8 : ℝ) / x < ((⌊(5 / 8 : ℝ) / x⌋₊ : ℕ) : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      have htx_lo : 5 / 8 < (t : ℝ) * x := by
        dsimp [t]; push_cast
        exact (div_lt_iff₀ hx_pos).mp hfl2
      have htx_hi : (t : ℝ) * x ≤ 7 / 8 := by
        dsimp [t]; push_cast
        have hm := (le_div_iff₀ hx_pos).mp hfl1
        linarith
      refine ⟨t, by dsimp [t]; omega, ht_le, ?_⟩
      have hsin := sin_two_pi_le_neg_half_on_five_eighths htx_lo.le htx_hi
      have hmul : 2 * Real.pi * (t : ℝ) * x = 2 * Real.pi * ((t : ℝ) * x) := by ring
      rw [hmul]
      linarith
    · -- 1/4 < x ≤ 1/2 - δ: split into (1/4, 7/24], (7/24, 5/16), [5/16, 7/16], and (7/16, 1/2 - δ]
      rcases le_or_gt x (7 / 24) with hc1 | hc1'
      · refine ⟨3, by omega, by omega, ?_⟩
        have hsin := sin_two_pi_le_neg_half_on_five_eighths
          (y := 3 * x) (by linarith) (by linarith)
        have hmul : 2 * Real.pi * ((3 : ℕ) : ℝ) * x = 2 * Real.pi * (3 * x) := by push_cast; ring
        rw [hmul]; linarith
      · rcases lt_or_ge x (5 / 16) with hc2 | hc2'
        · refine ⟨6, by omega, by omega, ?_⟩
          have hsin := sin_two_pi_le_neg_half_on_five_eighths
            (y := 6 * x - 1) (by linarith) (by linarith)
          have hang : 2 * Real.pi * ((6 : ℕ) : ℝ) * x =
              2 * Real.pi * (6 * x - 1) + (1 : ℤ) * (2 * Real.pi) := by push_cast; ring
          rw [hang, Real.sin_add_int_mul_two_pi]; linarith
        · rcases le_or_gt x (7 / 16) with hc3 | hc3'
          · refine ⟨2, by omega, by omega, ?_⟩
            have hsin := sin_two_pi_le_neg_half_on_five_eighths
              (y := 2 * x) (by linarith) (by linarith)
            have hmul : 2 * Real.pi * ((2 : ℕ) : ℝ) * x = 2 * Real.pi * (2 * x) := by push_cast; ring
            rw [hmul]; linarith
          · -- 7/16 < x ≤ 1/2 - δ: let y = 1/2 - x ∈ [δ, 1/16), so 2y ∈ [2δ, 1/8)
            let y : ℝ := 1 / 2 - x
            have hy_lo : δ ≤ y := by dsimp [y]; linarith
            have hy_hi : y < 1 / 16 := by dsimp [y]; linarith
            have h2y_pos : 0 < 2 * y := by linarith
            let m : ℕ := ⌊(1 / 8 : ℝ) / (2 * y)⌋₊ + 1
            have hm_le : 2 * m ≤ 2 * ⌊1 / δ⌋₊ + 6 := by
              have hdiv_le : (1 / 8 : ℝ) / (2 * y) ≤ 1 / δ := by
                calc
                  (1 / 8 : ℝ) / (2 * y) ≤ 1 / (2 * y) :=
                    div_le_div_of_nonneg_right (by norm_num) h2y_pos.le
                  _ ≤ 1 / δ := one_div_le_one_div_of_le hδ0 (by linarith)
              have hfl_le : ⌊(1 / 8 : ℝ) / (2 * y)⌋₊ ≤ ⌊1 / δ⌋₊ := Nat.floor_mono hdiv_le
              dsimp [m]; omega
            have hfl1 : ((⌊(1 / 8 : ℝ) / (2 * y)⌋₊ : ℕ) : ℝ) ≤ (1 / 8 : ℝ) / (2 * y) :=
              Nat.floor_le (by positivity)
            have hfl2 : (1 / 8 : ℝ) / (2 * y) < ((⌊(1 / 8 : ℝ) / (2 * y)⌋₊ : ℕ) : ℝ) + 1 :=
              Nat.lt_floor_add_one _
            have hm2y_lo : 1 / 8 < (m : ℝ) * (2 * y) := by
              dsimp [m]; push_cast
              exact (div_lt_iff₀ h2y_pos).mp hfl2
            have hm2y_hi : (m : ℝ) * (2 * y) ≤ 1 / 4 := by
              dsimp [m]; push_cast
              have hm' := (le_div_iff₀ h2y_pos).mp hfl1
              linarith
            refine ⟨2 * m, by dsimp [m]; omega, hm_le, ?_⟩
            have hang : 2 * Real.pi * ((2 * m : ℕ) : ℝ) * x =
                2 * Real.pi * (1 - (m : ℝ) * (2 * y)) + ((m : ℤ) - 1 : ℤ) * (2 * Real.pi) := by
              dsimp [y]; push_cast; ring
            rw [hang, Real.sin_add_int_mul_two_pi]
            have hsin := sin_two_pi_le_neg_half_on_five_eighths
              (y := 1 - (m : ℝ) * (2 * y)) (by linarith) (by linarith)
            linarith

private lemma sin_lower_bound_of_cost_add_sin_nonneg {cost B x : ℝ}
    (hcost : 0 ≤ cost) (hB : 0 < B) (hx : |x| ≤ 1 / 4)
    (hnonneg : 0 ≤ cost + B * Real.sin (2 * Real.pi * x)) :
    - (cost / (4 * B)) ≤ x := by
  have hpi : 0 < Real.pi := Real.pi_pos
  rcases le_or_gt 0 x with hx0 | hx_neg
  · have hnn : 0 ≤ cost / (4 * B) := div_nonneg hcost (by positivity)
    linarith
  · have hnx_pos : 0 < -x := neg_pos.mpr hx_neg
    have hnx_le : -x ≤ 1 / 4 := by
      have := (abs_le.mp hx).1
      linarith
    have hj := Real.mul_le_sin (by positivity : 0 ≤ 2 * Real.pi * (-x)) (by nlinarith)
    have hsimp : 2 / Real.pi * (2 * Real.pi * (-x)) = 4 * (-x) := by
      field_simp [hpi.ne']; ring
    have hsin_neg : Real.sin (2 * Real.pi * x) = - Real.sin (2 * Real.pi * (-x)) := by
      have : 2 * Real.pi * x = -(2 * Real.pi * (-x)) := by ring
      rw [this, Real.sin_neg]
    have hbound : B * (4 * (-x)) ≤ cost := by
      have h1 : 4 * (-x) ≤ Real.sin (2 * Real.pi * (-x)) := by linarith
      have h2 : B * (4 * (-x)) ≤ B * Real.sin (2 * Real.pi * (-x)) :=
        mul_le_mul_of_nonneg_left h1 hB.le
      rw [hsin_neg] at hnonneg
      linarith
    rw [← neg_div, div_le_iff₀ (by positivity : 0 < 4 * B)]
    linarith

private lemma nearest_int_err_minimal (y : ℝ) (z : ℤ) :
    |y - ((⌊y + 1 / 2⌋ : ℤ) : ℝ)| ≤ |y - (z : ℝ)| := by
  let r : ℤ := ⌊y + 1 / 2⌋
  have hlo : - (1 / 2 : ℝ) ≤ y - (r : ℝ) := by
    dsimp [r]; linarith [Int.floor_le (y + 1 / 2)]
  have hhi : y - (r : ℝ) ≤ 1 / 2 := by
    dsimp [r]; linarith [Int.lt_floor_add_one (y + 1 / 2)]
  have hd_le : |y - (r : ℝ)| ≤ 1 / 2 := abs_le.mpr ⟨hlo, hhi⟩
  rcases lt_trichotomy z r with hlt | rfl | hgt
  · have hzr : (z : ℝ) ≤ (r : ℝ) - 1 := by
      have : z + 1 ≤ r := by omega
      exact_mod_cast (show z ≤ r - 1 by omega)
    have hdiff : 1 / 2 ≤ y - (z : ℝ) := by linarith
    have habs : 1 / 2 ≤ |y - (z : ℝ)| := le_trans hdiff (le_abs_self _)
    exact le_trans hd_le habs
  · exact le_rfl
  · have hzr : (r : ℝ) + 1 ≤ (z : ℝ) := by
      have : r + 1 ≤ z := by omega
      exact_mod_cast this
    have hdiff : y - (z : ℝ) ≤ - (1 / 2 : ℝ) := by linarith
    have habs : 1 / 2 ≤ |y - (z : ℝ)| := by
      have : 1 / 2 ≤ -(y - (z : ℝ)) := by linarith
      exact le_trans this (neg_le_abs _)
    exact le_trans hd_le habs

/-- **Theorem 2 (`mixed_degree_not_eventually_nonneg_of_two_beta_not_mem_span`):**
Unconditional mixed-degree multi-frequency positivity collapse: for **any** irrational `α : ℝ`,
any `β : ℝ` satisfying `∀ a b : ℤ, 2 * β ≠ a * α + b`, and any `R > 0`, `A > 0`, `B ≠ 0`, `C : ℝ`,
`R ^ n * ((A * n + C) * (1 - cos(2π n α)) + B * sin(2π n β))` is strictly negative infinitely
often (`¬ ∀ᶠ n in Filter.atTop, 0 ≤ u(n)`). -/
theorem mixed_degree_not_eventually_nonneg_of_two_beta_not_mem_span
    {R A B C α β : ℝ} (hR : 0 < R) (hA : 0 < A) (hB : B ≠ 0)
    (hα : Irrational α) (hspan : ∀ a b : ℤ, 2 * β ≠ (a : ℝ) * α + (b : ℝ)) :
    ¬ (∀ᶠ (n : ℕ) in Filter.atTop,
        0 ≤ R ^ n * ((A * (n : ℝ) + C) * (1 - Real.cos (2 * Real.pi * (n : ℝ) * α)) +
          B * Real.sin (2 * Real.pi * (n : ℝ) * β))) := by
  -- Reduce to the positive-B normalized case by orienting β ↦ ±β
  suffices hpos_case : ∀ (B' β' : ℝ), 0 < B' →
      (∀ a b : ℤ, 2 * β' ≠ (a : ℝ) * α + (b : ℝ)) →
      ¬ (∀ᶠ (n : ℕ) in Filter.atTop,
          0 ≤ (A * (n : ℝ) + C) * (1 - Real.cos (2 * Real.pi * (n : ℝ) * α)) +
            B' * Real.sin (2 * Real.pi * (n : ℝ) * β')) by
    intro hEv
    have hEv_norm : ∀ᶠ (n : ℕ) in Filter.atTop,
        0 ≤ (A * (n : ℝ) + C) * (1 - Real.cos (2 * Real.pi * (n : ℝ) * α)) +
          B * Real.sin (2 * Real.pi * (n : ℝ) * β) := by
      filter_upwards [hEv] with n hn
      have hRn : 0 < R ^ n := pow_pos hR n
      by_contra hlt
      push Not at hlt
      linarith [mul_neg_of_pos_of_neg hRn hlt]
    rcases lt_or_gt_of_ne hB with hB_neg | hB_pos
    · apply hpos_case (-B) (-β) (neg_pos.mpr hB_neg)
      · intro a b heq
        apply hspan (-a) (-b)
        push_cast
        linarith
      · filter_upwards [hEv_norm] with n hn
        have hang : 2 * Real.pi * (n : ℝ) * (-β) = -(2 * Real.pi * (n : ℝ) * β) := by ring
        rw [hang, Real.sin_neg]
        linarith
    · exact hpos_case B β hB_pos hspan hEv_norm
  clear hB hspan B β
  intro B β hB hspan hEv
  have hpi : 0 < Real.pi := Real.pi_pos
  rw [Filter.eventually_atTop] at hEv
  rcases hEv with ⟨N₀, hN₀⟩
  -- Cutoff N_C ensuring 0 ≤ A * n + C ≤ 2 * A * n
  let N_C : ℕ := max (max N₀ 1) (⌈|C| / A⌉₊ + 1)
  have hWeight : ∀ n : ℕ, N_C ≤ n → 0 ≤ A * (n : ℝ) + C ∧ A * (n : ℝ) + C ≤ 2 * A * (n : ℝ) := by
    intro n hn
    have hge : ⌈|C| / A⌉₊ + 1 ≤ n := le_trans (le_max_right _ _) hn
    have hceil : |C| / A ≤ (n : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast (show ⌈|C| / A⌉₊ ≤ n by omega))
    have hC_le : |C| ≤ (n : ℝ) * A := (div_le_iff₀ hA).mp hceil
    have h1 : -|C| ≤ C := neg_abs_le C
    have h2 : C ≤ |C| := le_abs_self C
    exact ⟨by linarith, by linarith⟩
  -- Convergent denominators & signed errors of 2 * q_k * β
  let qk (k : ℕ) : ℕ := (cfSeq α hα k).q
  let pk (k : ℕ) : ℤ := (cfSeq α hα k).p
  let rk (k : ℕ) : ℤ := ⌊2 * (qk k : ℝ) * β + 1 / 2⌋
  let dk (k : ℕ) : ℝ := 2 * (qk k : ℝ) * β - (rk k : ℝ)
  -- Step 1: Prove dk k → 0 as k → ∞
  have hdk_small : ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 8 → ∃ K_ε : ℕ, ∀ k ≥ K_ε, |dk k| < ε := by
    intro ε hε0 hε8
    let δ : ℝ := ε / 2
    have hδ0 : 0 < δ := half_pos hε0
    have hδ8 : δ ≤ 1 / 8 := by dsimp [δ]; linarith
    let T_max : ℕ := 2 * ⌊1 / δ⌋₊ + 6
    let Q_need : ℕ := max N_C (⌈(4 * A * Real.pi ^ 2 * (T_max : ℝ) ^ 3) / (4 * B * δ)⌉₊ + 1)
    obtain ⟨K_ε, hK_ε⟩ := cfSeq_q_tendsto_atTop α hα Q_need
    refine ⟨K_ε, fun k hk => ?_⟩
    by_contra hge_ε
    push Not at hge_ε
    let m_e : ℤ := ⌊(qk k : ℝ) * β + 1 / 2⌋
    let ek : ℝ := (qk k : ℝ) * β - (m_e : ℝ)
    have hek_lo1 : - (1 / 2 : ℝ) ≤ ek := by
      dsimp [ek, m_e]; linarith [Int.floor_le ((qk k : ℝ) * β + 1 / 2)]
    have hek_hi1 : ek ≤ 1 / 2 := by
      dsimp [ek, m_e]; linarith [Int.lt_floor_add_one ((qk k : ℝ) * β + 1 / 2)]
    have hek_ge_δ : δ ≤ |ek| := by
      have hm := nearest_int_err_minimal (2 * (qk k : ℝ) * β) (2 * m_e)
      have hrew : 2 * (qk k : ℝ) * β - ((2 * m_e : ℤ) : ℝ) = 2 * ek := by
        dsimp [ek]; push_cast; ring
      change |dk k| ≤ _ at hm
      rw [hrew, abs_mul, abs_two] at hm
      dsimp [δ]; linarith
    have hek_le_cap : |ek| ≤ 1 / 2 - δ := by
      rcases le_or_gt 0 ek with hek0 | hek_neg
      · have hm := nearest_int_err_minimal (2 * (qk k : ℝ) * β) (2 * m_e + 1)
        have hrew : 2 * (qk k : ℝ) * β - ((2 * m_e + 1 : ℤ) : ℝ) = 2 * ek - 1 := by
          dsimp [ek]; push_cast; ring
        change |dk k| ≤ _ at hm
        have hnp : 2 * ek - 1 ≤ 0 := by linarith
        rw [hrew, abs_of_nonpos hnp] at hm
        rw [abs_of_nonneg hek0]
        dsimp [δ]; linarith
      · have hm := nearest_int_err_minimal (2 * (qk k : ℝ) * β) (2 * m_e - 1)
        have hrew : 2 * (qk k : ℝ) * β - ((2 * m_e - 1 : ℤ) : ℝ) = 2 * ek + 1 := by
          dsimp [ek]; push_cast; ring
        change |dk k| ≤ _ at hm
        have hnn : 0 ≤ 2 * ek + 1 := by linarith
        rw [hrew, abs_of_nonneg hnn] at hm
        rw [abs_of_neg hek_neg]
        dsimp [δ]; linarith
    obtain ⟨t, ht1, ht_le, hsin_neg⟩ := exists_mult_sin_two_pi_neg hδ0 hδ8 hek_ge_δ hek_le_cap
    let n : ℕ := t * qk k
    have hqk_ge : Q_need ≤ qk k := hK_ε k hk
    have hn_ge_q : qk k ≤ n := Nat.le_mul_of_pos_left (qk k) (by omega)
    have hn_ge_NC : N_C ≤ n := le_trans (le_trans (le_max_left _ _) hqk_ge) hn_ge_q
    have hn_ge_N₀ : N₀ ≤ n := le_trans (le_trans (le_max_left N₀ 1) (le_max_left _ _)) hn_ge_NC
    have hW_n := hWeight n hn_ge_NC
    -- Bound cosine cost at n = t * qk k
    have herr_qk : |(qk k : ℝ) * α - (pk k : ℝ)| < 1 / (qk k : ℝ) := by
      have h1 := (cfSeq_step_rel α hα k).2.2.2
      have hmono : (qk k : ℝ) ≤ (qk (k + 1) : ℝ) :=
        by exact_mod_cast cfSeq_q_mono α hα (Nat.le_succ k)
      have hq_pos : (0 : ℝ) < (qk k : ℝ) := by
        dsimp [qk]; exact Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one (cfSeq α hα k).hq)
      exact lt_of_lt_of_le h1 (one_div_le_one_div_of_le hq_pos hmono)
    have herr_n : |(n : ℝ) * α - (((t : ℤ) * pk k : ℤ) : ℝ)| ≤ (t : ℝ) / (qk k : ℝ) := by
      have hrew : (n : ℝ) * α - (((t : ℤ) * pk k : ℤ) : ℝ) = (t : ℝ) * ((qk k : ℝ) * α - (pk k : ℝ)) := by
        dsimp [n]; push_cast; ring
      rw [hrew, abs_mul, abs_of_nonneg (Nat.cast_nonneg t)]
      have hm := mul_le_mul_of_nonneg_left herr_qk.le (Nat.cast_nonneg t)
      rwa [mul_one_div] at hm
    have hcos_n : 1 - Real.cos (2 * Real.pi * (n : ℝ) * α) ≤
        2 * Real.pi ^ 2 * ((t : ℝ) / (qk k : ℝ)) ^ 2 := by
      have h1 := one_sub_cos_two_pi_le ((n : ℝ) * α) ((t : ℤ) * pk k)
      have hmul : 2 * Real.pi * ((n : ℝ) * α) = 2 * Real.pi * (n : ℝ) * α := by ring
      rw [hmul] at h1
      have hsq : ((n : ℝ) * α - (((t : ℤ) * pk k : ℤ) : ℝ)) ^ 2 ≤ ((t : ℝ) / (qk k : ℝ)) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) herr_n 2
      exact le_trans h1 (mul_le_mul_of_nonneg_left hsq (by positivity))
    have hqk_pos : (0 : ℝ) < (qk k : ℝ) := by
      dsimp [qk]; exact Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one (cfSeq α hα k).hq)
    have hcost_n : (A * (n : ℝ) + C) * (1 - Real.cos (2 * Real.pi * (n : ℝ) * α)) ≤
        (4 * A * Real.pi ^ 2 * (T_max : ℝ) ^ 3) / (qk k : ℝ) := by
      have h1 : (A * (n : ℝ) + C) * (1 - Real.cos (2 * Real.pi * (n : ℝ) * α)) ≤
          (2 * A * (n : ℝ)) * (2 * Real.pi ^ 2 * ((t : ℝ) / (qk k : ℝ)) ^ 2) := by
        have hcos_nn : 0 ≤ 1 - Real.cos (2 * Real.pi * (n : ℝ) * α) := by
          linarith [Real.cos_le_one (2 * Real.pi * (n : ℝ) * α)]
        exact mul_le_mul hW_n.2 hcos_n hcos_nn (by positivity)
      have h2 : (2 * A * (n : ℝ)) * (2 * Real.pi ^ 2 * ((t : ℝ) / (qk k : ℝ)) ^ 2) =
          (4 * A * Real.pi ^ 2 * (t : ℝ) ^ 3) / (qk k : ℝ) := by
        dsimp [n]; push_cast; field_simp [hqk_pos.ne']; ring
      have ht_cast : (t : ℝ) ≤ (T_max : ℝ) := by exact_mod_cast ht_le
      have ht3 : (t : ℝ) ^ 3 ≤ (T_max : ℝ) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg t) ht_cast 3
      have h3 : (4 * A * Real.pi ^ 2 * (t : ℝ) ^ 3) / (qk k : ℝ) ≤
          (4 * A * Real.pi ^ 2 * (T_max : ℝ) ^ 3) / (qk k : ℝ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ht3 (by positivity)) hqk_pos.le
      linarith
    have hcost_lt : (4 * A * Real.pi ^ 2 * (T_max : ℝ) ^ 3) / (qk k : ℝ) < 4 * B * δ := by
      rw [div_lt_iff₀ hqk_pos]
      have hq_gt : ⌈(4 * A * Real.pi ^ 2 * (T_max : ℝ) ^ 3) / (4 * B * δ)⌉₊ + 1 ≤ qk k :=
        le_trans (le_max_right _ _) hqk_ge
      have hceil : (4 * A * Real.pi ^ 2 * (T_max : ℝ) ^ 3) / (4 * B * δ) < (qk k : ℝ) := by
        have hle := Nat.le_ceil ((4 * A * Real.pi ^ 2 * (T_max : ℝ) ^ 3) / (4 * B * δ))
        have hlt : ((⌈(4 * A * Real.pi ^ 2 * (T_max : ℝ) ^ 3) / (4 * B * δ)⌉₊ : ℕ) : ℝ) < (qk k : ℝ) := by
          exact_mod_cast (show ⌈(4 * A * Real.pi ^ 2 * (T_max : ℝ) ^ 3) / (4 * B * δ)⌉₊ < qk k by omega)
        exact lt_of_le_of_lt hle hlt
      have hm := (div_lt_iff₀ (by positivity : 0 < 4 * B * δ)).mp hceil
      linarith
    -- Evaluate sin(2π * n * β) = sin(2π * t * ek) ≤ - 4 * δ
    have hsin_eq : Real.sin (2 * Real.pi * (n : ℝ) * β) = Real.sin (2 * Real.pi * (t : ℝ) * ek) := by
      have hang : 2 * Real.pi * (n : ℝ) * β =
          2 * Real.pi * (t : ℝ) * ek + ((t : ℤ) * m_e : ℤ) * (2 * Real.pi) := by
        dsimp [n, ek]; push_cast; ring
      rw [hang, Real.sin_add_int_mul_two_pi]
    have hBsin : B * Real.sin (2 * Real.pi * (n : ℝ) * β) ≤ - (4 * B * δ) := by
      rw [hsin_eq]
      have hm := mul_le_mul_of_nonneg_left hsin_neg hB.le
      linarith
    have hneg_val : (A * (n : ℝ) + C) * (1 - Real.cos (2 * Real.pi * (n : ℝ) * α)) +
        B * Real.sin (2 * Real.pi * (n : ℝ) * β) < 0 := by linarith
    exact absurd (hN₀ n hn_ge_N₀) (not_le.mpr hneg_val)
  -- Step 2: Obtain K₁ where |dk k| < 1 / 8 and q_{k - 2} ≥ N_C for all k ≥ K₁
  obtain ⟨K_d8, hK_d8⟩ := hdk_small (1 / 8) (by norm_num) le_rfl
  obtain ⟨K_qN, hK_qN⟩ := cfSeq_q_tendsto_atTop α hα N_C
  let K₁ : ℕ := max (K_d8 + 2) (K_qN + 2)
  let C₁ : ℝ := (8 * A * Real.pi ^ 2) / B
  let C₂ : ℝ := (32 * A * Real.pi ^ 2) / B
  have hC₂_pos : 0 < C₂ := by dsimp [C₂]; positivity
  -- Lower bound at n = 2 * q_j (j ≥ K₁ - 1) and difference bound at n = 2 * (q_j - q_{j-1}) (j ≥ K₁)
  have hlow_dk : ∀ j : ℕ, K₁ - 1 ≤ j →
      - (C₁ * (qk j : ℝ) / ((qk (j + 1) : ℝ) ^ 2)) ≤ dk j := by
    intro j hj
    have hj_d8 : K_d8 ≤ j := by dsimp [K₁] at hj; omega
    have hj_qN : K_qN ≤ j := by dsimp [K₁] at hj; omega
    have hqj_NC : N_C ≤ qk j := hK_qN j hj_qN
    let n : ℕ := 2 * qk j
    have hn_NC : N_C ≤ n := by dsimp [n]; omega
    have hn_N₀ : N₀ ≤ n := le_trans (le_trans (le_max_left N₀ 1) (le_max_left _ _)) hn_NC
    have hWn := hWeight n hn_NC
    have herr_j : |(qk j : ℝ) * α - (pk j : ℝ)| < 1 / (qk (j + 1) : ℝ) :=
      (cfSeq_step_rel α hα j).2.2.2
    have herr_2j : |(n : ℝ) * α - ((2 * pk j : ℤ) : ℝ)| ≤ 2 / (qk (j + 1) : ℝ) := by
      have hrew : (n : ℝ) * α - ((2 * pk j : ℤ) : ℝ) = 2 * ((qk j : ℝ) * α - (pk j : ℝ)) := by
        dsimp [n]; push_cast; ring
      rw [hrew, abs_mul, abs_two]
      have h2div : (2 : ℝ) / (qk (j + 1) : ℝ) = 2 * (1 / (qk (j + 1) : ℝ)) := by ring
      linarith
    have hcos_2j : 1 - Real.cos (2 * Real.pi * (n : ℝ) * α) ≤
        2 * Real.pi ^ 2 * (2 / (qk (j + 1) : ℝ)) ^ 2 := by
      have h1 := one_sub_cos_two_pi_le ((n : ℝ) * α) (2 * pk j)
      have hmul : 2 * Real.pi * ((n : ℝ) * α) = 2 * Real.pi * (n : ℝ) * α := by ring
      rw [hmul] at h1
      have hsq : ((n : ℝ) * α - ((2 * pk j : ℤ) : ℝ)) ^ 2 ≤ (2 / (qk (j + 1) : ℝ)) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) herr_2j 2
      exact le_trans h1 (mul_le_mul_of_nonneg_left hsq (by positivity))
    have hcost_le : (A * (n : ℝ) + C) * (1 - Real.cos (2 * Real.pi * (n : ℝ) * α)) ≤
        (32 * A * Real.pi ^ 2 * (qk j : ℝ)) / ((qk (j + 1) : ℝ) ^ 2) := by
      have hcos_nn : 0 ≤ 1 - Real.cos (2 * Real.pi * (n : ℝ) * α) := by
        linarith [Real.cos_le_one (2 * Real.pi * (n : ℝ) * α)]
      have hm := mul_le_mul hWn.2 hcos_2j hcos_nn (by positivity)
      have hrhs : (2 * A * (n : ℝ)) * (2 * Real.pi ^ 2 * (2 / (qk (j + 1) : ℝ)) ^ 2) =
          (32 * A * Real.pi ^ 2 * (qk j : ℝ)) / ((qk (j + 1) : ℝ) ^ 2) := by
        dsimp [n]; push_cast; ring
      linarith
    have hsin_eq : Real.sin (2 * Real.pi * (n : ℝ) * β) = Real.sin (2 * Real.pi * dk j) := by
      have hang : 2 * Real.pi * (n : ℝ) * β =
          2 * Real.pi * dk j + (rk j : ℝ) * (2 * Real.pi) := by
        dsimp [n, dk]; push_cast; ring
      rw [hang]
      exact Real.sin_add_int_mul_two_pi (2 * Real.pi * dk j) (rk j)
    have hnonneg : 0 ≤ (32 * A * Real.pi ^ 2 * (qk j : ℝ)) / ((qk (j + 1) : ℝ) ^ 2) +
        B * Real.sin (2 * Real.pi * dk j) := by
      have hn0 := hN₀ n hn_N₀
      rw [hsin_eq] at hn0
      linarith
    have hdk_quarter : |dk j| ≤ 1 / 4 := le_trans (hK_d8 j hj_d8).le (by norm_num)
    have hlb := sin_lower_bound_of_cost_add_sin_nonneg (by positivity) hB hdk_quarter hnonneg
    have hrew_c : ((32 * A * Real.pi ^ 2 * (qk j : ℝ)) / ((qk (j + 1) : ℝ) ^ 2)) / (4 * B) =
        C₁ * (qk j : ℝ) / ((qk (j + 1) : ℝ) ^ 2) := by
      dsimp [C₁]; field_simp [hB.ne']; ring
    rwa [hrew_c] at hlb
  have hdiff_dk : ∀ j : ℕ, K₁ ≤ j →
      dk (j - 1) - dk j ≤ C₂ / (qk j : ℝ) := by
    intro j hj
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, j = m + 2 := ⟨j - 2, by dsimp [K₁] at hj; omega⟩
    have hm_qN : K_qN ≤ m := by dsimp [K₁] at hj; omega
    have hm1_d8 : K_d8 ≤ m + 1 := by dsimp [K₁] at hj; omega
    have hm2_d8 : K_d8 ≤ m + 2 := by dsimp [K₁] at hj; omega
    -- q_{m+2} ≥ q_{m+1} + q_m, so q_{m+2} - q_{m+1} ≥ q_m ≥ N_C ≥ 1
    have hstep_m1 := cfSeq_step_rel α hα (m + 1)
    have hqp_eq : (cfSeq α hα (m + 1)).qPrev = qk m := (cfSeq_step_rel α hα m).1
    have hq_diff_ge : qk m ≤ qk (m + 2) - qk (m + 1) := by
      have h1 : qk (m + 1) + (cfSeq α hα (m + 1)).qPrev ≤ qk (m + 2) := hstep_m1.2.2.1
      rw [hqp_eq] at h1
      omega
    have hqm_NC : N_C ≤ qk m := hK_qN m hm_qN
    let n : ℕ := 2 * (qk (m + 2) - qk (m + 1))
    have hn_NC : N_C ≤ n := by dsimp [n]; omega
    have hn_N₀ : N₀ ≤ n := le_trans (le_trans (le_max_left N₀ 1) (le_max_left _ _)) hn_NC
    have hn_le_2q : (n : ℝ) ≤ 2 * (qk (m + 2) : ℝ) := by
      have : n ≤ 2 * qk (m + 2) := by dsimp [n]; omega
      exact_mod_cast this
    have hWn := hWeight n hn_NC
    -- Error |(q_{m+2} - q_{m+1}) α - (p_{m+2} - p_{m+1})| ≤ 2 / q_{m+2}
    have herr_m2 : |(qk (m + 2) : ℝ) * α - (pk (m + 2) : ℝ)| < 1 / (qk (m + 2) : ℝ) := by
      have h1 := (cfSeq_step_rel α hα (m + 2)).2.2.2
      have hmono : (qk (m + 2) : ℝ) ≤ (qk (m + 3) : ℝ) :=
        by exact_mod_cast cfSeq_q_mono α hα (Nat.le_succ _)
      have hpos : (0 : ℝ) < (qk (m + 2) : ℝ) := by
        dsimp [qk]; exact Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one (cfSeq α hα (m + 2)).hq)
      exact lt_of_lt_of_le h1 (one_div_le_one_div_of_le hpos hmono)
    have herr_m1 : |(qk (m + 1) : ℝ) * α - (pk (m + 1) : ℝ)| < 1 / (qk (m + 2) : ℝ) :=
      hstep_m1.2.2.2
    have hsub_nat : ((qk (m + 2) - qk (m + 1) : ℕ) : ℝ) = (qk (m + 2) : ℝ) - (qk (m + 1) : ℝ) :=
      Nat.cast_sub (cfSeq_q_mono α hα (Nat.le_succ _))
    have herr_n : |(n : ℝ) * α - ((2 * (pk (m + 2) - pk (m + 1)) : ℤ) : ℝ)| ≤
        4 / (qk (m + 2) : ℝ) := by
      have hrew : (n : ℝ) * α - ((2 * (pk (m + 2) - pk (m + 1)) : ℤ) : ℝ) =
          2 * (((qk (m + 2) : ℝ) * α - (pk (m + 2) : ℝ)) -
            ((qk (m + 1) : ℝ) * α - (pk (m + 1) : ℝ))) := by
        dsimp [n]; push_cast; rw [hsub_nat]; ring
      rw [hrew, abs_mul, abs_two]
      have htri := abs_sub ((qk (m + 2) : ℝ) * α - (pk (m + 2) : ℝ))
        ((qk (m + 1) : ℝ) * α - (pk (m + 1) : ℝ))
      have h4div : (4 : ℝ) / (qk (m + 2) : ℝ) = 4 * (1 / (qk (m + 2) : ℝ)) := by ring
      linarith
    have hcos_n : 1 - Real.cos (2 * Real.pi * (n : ℝ) * α) ≤
        2 * Real.pi ^ 2 * (4 / (qk (m + 2) : ℝ)) ^ 2 := by
      have h1 := one_sub_cos_two_pi_le ((n : ℝ) * α) (2 * (pk (m + 2) - pk (m + 1)))
      have hmul : 2 * Real.pi * ((n : ℝ) * α) = 2 * Real.pi * (n : ℝ) * α := by ring
      rw [hmul] at h1
      have hsq : ((n : ℝ) * α - ((2 * (pk (m + 2) - pk (m + 1)) : ℤ) : ℝ)) ^ 2 ≤
          (4 / (qk (m + 2) : ℝ)) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) herr_n 2
      exact le_trans h1 (mul_le_mul_of_nonneg_left hsq (by positivity))
    have hq2_pos : (0 : ℝ) < (qk (m + 2) : ℝ) := by
      dsimp [qk]; exact Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one (cfSeq α hα (m + 2)).hq)
    have hcost_le : (A * (n : ℝ) + C) * (1 - Real.cos (2 * Real.pi * (n : ℝ) * α)) ≤
        (128 * A * Real.pi ^ 2) / (qk (m + 2) : ℝ) := by
      have hcos_nn : 0 ≤ 1 - Real.cos (2 * Real.pi * (n : ℝ) * α) := by
        linarith [Real.cos_le_one (2 * Real.pi * (n : ℝ) * α)]
      have hW_2q : A * (n : ℝ) + C ≤ 4 * A * (qk (m + 2) : ℝ) := by nlinarith [hWn.2, hn_le_2q]
      have hm := mul_le_mul hW_2q hcos_n hcos_nn (by positivity)
      have hrhs : (4 * A * (qk (m + 2) : ℝ)) * (2 * Real.pi ^ 2 * (4 / (qk (m + 2) : ℝ)) ^ 2) =
          (128 * A * Real.pi ^ 2) / (qk (m + 2) : ℝ) := by
        field_simp [hq2_pos.ne']; ring
      linarith
    have hsin_eq : Real.sin (2 * Real.pi * (n : ℝ) * β) =
        Real.sin (2 * Real.pi * (dk (m + 2) - dk (m + 1))) := by
      have hang : 2 * Real.pi * (n : ℝ) * β =
          2 * Real.pi * (dk (m + 2) - dk (m + 1)) +
            ((rk (m + 2) - rk (m + 1) : ℤ) : ℝ) * (2 * Real.pi) := by
        dsimp [n, dk]; push_cast; rw [hsub_nat]; ring
      rw [hang]
      exact Real.sin_add_int_mul_two_pi _ (rk (m + 2) - rk (m + 1))
    have hnonneg : 0 ≤ (128 * A * Real.pi ^ 2) / (qk (m + 2) : ℝ) +
        B * Real.sin (2 * Real.pi * (dk (m + 2) - dk (m + 1))) := by
      have hn0 := hN₀ n hn_N₀
      rw [hsin_eq] at hn0
      linarith
    have hd_quarter : |dk (m + 2) - dk (m + 1)| ≤ 1 / 4 := by
      have h1 := (hK_d8 (m + 2) hm2_d8).le
      have h2 := (hK_d8 (m + 1) hm1_d8).le
      have htri := abs_sub (dk (m + 2)) (dk (m + 1))
      linarith
    have hlb := sin_lower_bound_of_cost_add_sin_nonneg (by positivity) hB hd_quarter hnonneg
    have hrew_c : ((128 * A * Real.pi ^ 2) / (qk (m + 2) : ℝ)) / (4 * B) =
        C₂ / (qk (m + 2) : ℝ) := by
      dsimp [C₂]; field_simp [hB.ne']; ring
    rw [hrew_c] at hlb
    change dk (m + 1) - dk (m + 2) ≤ C₂ / (qk (m + 2) : ℝ)
    linarith
  -- Step 3: Telescope dk (k - 1) ≤ 5 * C₂ / qk k for all k ≥ K₁
  have htele_upper : ∀ k : ℕ, K₁ ≤ k → dk (k - 1) ≤ (5 * C₂) / (qk k : ℝ) := by
    intro k hk
    have hqk_pos : (0 : ℝ) < (qk k : ℝ) := by
      dsimp [qk]; exact Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one (cfSeq α hα k).hq)
    let ε_t : ℝ := min (1 / 8) (C₂ / (qk k : ℝ))
    have hεt_pos : 0 < ε_t := lt_min (by norm_num) (div_pos hC₂_pos hqk_pos)
    have hεt_8 : ε_t ≤ 1 / 8 := min_le_left _ _
    obtain ⟨K_far, hK_far⟩ := hdk_small ε_t hεt_pos hεt_8
    let M : ℕ := max k K_far
    have htel : ∀ r : ℕ, dk (k - 1) - dk (k + r) ≤
        C₂ * ∑ j ∈ Finset.range (r + 1), (1 : ℝ) / (qk (k + j) : ℝ) := by
      intro r
      induction r with
      | zero =>
          rw [Nat.zero_add, Finset.range_one, Finset.sum_singleton, Nat.add_zero, mul_one_div]
          exact hdiff_dk k hk
      | succ r ih =>
          have hstep := hdiff_dk (k + r + 1) (by omega)
          have hsub : k + r + 1 - 1 = k + r := by omega
          rw [hsub] at hstep
          rw [Finset.sum_range_succ, mul_add, mul_one_div]
          have hadd : k + (r + 1) = k + r + 1 := by omega
          rw [hadd]
          linarith
    have hM_ge_k : k ≤ M := le_max_left k K_far
    obtain ⟨r, hMr⟩ : ∃ r : ℕ, M = k + r := ⟨M - k, (Nat.add_sub_of_le hM_ge_k).symm⟩
    have ht1 := htel r
    have hsum_b := cfSeq_sum_inv_q_le α hα k r
    have ht2 : dk (k - 1) - dk M ≤ C₂ * (4 / (qk k : ℝ)) := by
      rw [← hMr] at ht1
      exact le_trans ht1 (mul_le_mul_of_nonneg_left hsum_b hC₂_pos.le)
    have hM_far : K_far ≤ M := le_max_right k K_far
    have hdM_lt : dk M ≤ C₂ / (qk k : ℝ) :=
      le_trans (le_abs_self _) (le_trans (hK_far M hM_far).le (min_le_right _ _))
    linarith [show C₂ * (4 / (qk k : ℝ)) + C₂ / (qk k : ℝ) = (5 * C₂) / (qk k : ℝ) by ring]
  -- Step 4: Uniform O(1) bound on a_k = σ_k * (q_{k-1} * r_k - q_k * r_{k-1}) and Finset.min' gap contradiction
  let M_nat : ℕ := ⌈5 * C₂ + C₁⌉₊ + 1
  have hAk_bound : ∀ k : ℕ, K₁ ≤ k →
      |(qk (k - 1) : ℝ) * (rk k : ℝ) - (qk k : ℝ) * (rk (k - 1) : ℝ)| ≤ (M_nat : ℝ) := by
    intro k hk
    have hqk_pos : (0 : ℝ) < (qk k : ℝ) := by
      dsimp [qk]; exact Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one (cfSeq α hα k).hq)
    have hqk1_pos : (0 : ℝ) < (qk (k + 1) : ℝ) := by
      dsimp [qk]; exact Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one (cfSeq α hα (k + 1)).hq)
    have hq_prev_le : (qk (k - 1) : ℝ) ≤ (qk k : ℝ) :=
      by exact_mod_cast cfSeq_q_mono α hα (show k - 1 ≤ k by omega)
    have hq_next_ge : (qk k : ℝ) ≤ (qk (k + 1) : ℝ) :=
      by exact_mod_cast cfSeq_q_mono α hα (Nat.le_succ k)
    -- Bound |qk k * dk (k - 1)| ≤ max(C₁, 5 * C₂)
    have h1_up : (qk k : ℝ) * dk (k - 1) ≤ 5 * C₂ := by
      have hu := htele_upper k hk
      have hm := mul_le_mul_of_nonneg_left hu hqk_pos.le
      rwa [mul_div_cancel₀ _ hqk_pos.ne'] at hm
    have h1_lo : - C₁ ≤ (qk k : ℝ) * dk (k - 1) := by
      have hl := hlow_dk (k - 1) (by omega)
      have hsub : k - 1 + 1 = k := by dsimp [K₁] at hk; omega
      rw [hsub] at hl
      have hm := mul_le_mul_of_nonneg_left hl hqk_pos.le
      have hsimp : (qk k : ℝ) * (-(C₁ * (qk (k - 1) : ℝ) / (qk k : ℝ) ^ 2)) =
          - (C₁ * ((qk (k - 1) : ℝ) / (qk k : ℝ))) := by field_simp [hqk_pos.ne']
      rw [hsimp] at hm
      have hrat : (qk (k - 1) : ℝ) / (qk k : ℝ) ≤ 1 := (div_le_one hqk_pos).mpr hq_prev_le
      have hC1_pos : 0 < C₁ := by dsimp [C₁]; positivity
      nlinarith
    -- Bound |qk (k - 1) * dk k| ≤ max(C₁, 5 * C₂)
    have h2_up : (qk (k - 1) : ℝ) * dk k ≤ 5 * C₂ := by
      have hu := htele_upper (k + 1) (by omega)
      have hsub : k + 1 - 1 = k := by omega
      rw [hsub] at hu
      have hu' : dk k ≤ (5 * C₂) / (qk k : ℝ) :=
        le_trans hu (div_le_div_of_nonneg_left (by positivity) hqk_pos hq_next_ge)
      have hqp_nn : (0 : ℝ) ≤ (qk (k - 1) : ℝ) := Nat.cast_nonneg _
      have hm := mul_le_mul_of_nonneg_left hu' hqp_nn
      have hle2 : (qk (k - 1) : ℝ) * ((5 * C₂) / (qk k : ℝ)) ≤ (qk k : ℝ) * ((5 * C₂) / (qk k : ℝ)) :=
        mul_le_mul_of_nonneg_right hq_prev_le (by positivity)
      rw [mul_div_cancel₀ _ hqk_pos.ne'] at hle2
      linarith
    have h2_lo : - C₁ ≤ (qk (k - 1) : ℝ) * dk k := by
      have hl := hlow_dk k (by omega)
      have hqp_nn : (0 : ℝ) ≤ (qk (k - 1) : ℝ) := Nat.cast_nonneg _
      have hm := mul_le_mul_of_nonneg_left hl hqp_nn
      have hle1 : (qk (k - 1) : ℝ) * (qk k : ℝ) ≤ (qk (k + 1) : ℝ) ^ 2 := by
        nlinarith [hq_prev_le, hq_next_ge]
      have hC1_pos : 0 < C₁ := by dsimp [C₁]; positivity
      have hfrac : C₁ * ((qk (k - 1) : ℝ) * (qk k : ℝ)) / ((qk (k + 1) : ℝ) ^ 2) ≤ C₁ := by
        rw [div_le_iff₀ (sq_pos_of_pos hqk1_pos)]
        nlinarith
      have hrew : (qk (k - 1) : ℝ) * (-(C₁ * (qk k : ℝ) / (qk (k + 1) : ℝ) ^ 2)) =
          - (C₁ * ((qk (k - 1) : ℝ) * (qk k : ℝ)) / ((qk (k + 1) : ℝ) ^ 2)) := by ring
      rw [hrew] at hm
      linarith
    have hid : (qk (k - 1) : ℝ) * (rk k : ℝ) - (qk k : ℝ) * (rk (k - 1) : ℝ) =
        (qk k : ℝ) * dk (k - 1) - (qk (k - 1) : ℝ) * dk k := by
      dsimp [dk]; ring
    rw [hid]
    have hM_ge : 5 * C₂ + C₁ ≤ (M_nat : ℝ) := by
      dsimp [M_nat]; push_cast
      linarith [Nat.le_ceil (5 * C₂ + C₁)]
    have hC1_pos : 0 < C₁ := by dsimp [C₁]; positivity
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩
  -- Finite box S = [-M_nat, M_nat] of candidate integer coefficients a
  let S : Finset ℤ := Finset.Icc (-(M_nat : ℤ)) (M_nat : ℤ)
  have hS_ne : S.Nonempty := ⟨0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  let distInt (a : ℤ) : ℝ :=
    |(2 * β - (a : ℝ) * α) - ((⌊2 * β - (a : ℝ) * α + 1 / 2⌋ : ℤ) : ℝ)|
  have hdist_pos : ∀ a : ℤ, 0 < distInt a := by
    intro a
    dsimp [distInt]
    rw [abs_pos]
    intro h0
    have heq : 2 * β = (a : ℝ) * α + ((⌊2 * β - (a : ℝ) * α + 1 / 2⌋ : ℤ) : ℝ) := by linarith
    exact hspan a ⌊2 * β - (a : ℝ) * α + 1 / 2⌋ heq
  let gaps : Finset ℝ := S.image distInt
  let ε_gap : ℝ := gaps.min' (hS_ne.image distInt)
  have hε_gap_pos : 0 < ε_gap := by
    obtain ⟨a₀, _, ha₀_eq⟩ := Finset.mem_image.mp (Finset.min'_mem gaps (hS_ne.image distInt))
    change 0 < gaps.min' (hS_ne.image distInt)
    rw [← ha₀_eq]
    exact hdist_pos a₀
  -- Pick a single index k ≥ K₁ with (1 + M_nat) / qk k < ε_gap / 2 and |dk k| ≤ 1 / 8
  let Q_final : ℕ := ⌈(2 * (1 + (M_nat : ℝ))) / ε_gap⌉₊ + 1
  obtain ⟨K_fin, hK_fin⟩ := cfSeq_q_tendsto_atTop α hα Q_final
  let k : ℕ := max K₁ K_fin
  have hk_K₁ : K₁ ≤ k := le_max_left K₁ K_fin
  have hk_fin : K_fin ≤ k := le_max_right K₁ K_fin
  obtain ⟨m, hm_eq⟩ : ∃ m : ℕ, k = m + 1 := ⟨k - 1, by dsimp [K₁] at hk_K₁; omega⟩
  have hsub_k : k - 1 = m := by omega
  let σ : ℤ := pk k * (qk m : ℤ) - (qk k : ℤ) * pk m
  have hσ_sq : σ * σ = 1 := by
    dsimp [σ, pk, qk]
    rw [hm_eq]
    have hqp := (cfSeq_step_rel α hα m).1
    have hpp := (cfSeq_step_rel α hα m).2.1
    rw [← hqp, ← hpp]
    exact (cfSeq α hα (m + 1)).hdet_sq
  have hσ_abs : |(σ : ℝ)| = 1 := by
    have hc : ((σ : ℝ)) ^ 2 = 1 := by
      have hi : ((σ * σ : ℤ) : ℝ) = 1 := by exact_mod_cast hσ_sq
      push_cast at hi
      nlinarith
    exact (sq_eq_one_iff.mp (by rw [sq_abs]; exact hc)).resolve_right
      (by linarith [abs_nonneg (σ : ℝ)])
  let a_lin : ℤ := σ * ((qk m : ℤ) * rk k - (qk k : ℤ) * rk m)
  let b_lin : ℤ := σ * (pk k * rk m - pk m * rk k)
  have halin_mem : a_lin ∈ S := by
    have hab : |(a_lin : ℝ)| ≤ (M_nat : ℝ) := by
      dsimp [a_lin]; push_cast
      rw [abs_mul, hσ_abs, one_mul, ← hsub_k]
      exact hAk_bound k hk_K₁
    have hab_int : -(M_nat : ℤ) ≤ a_lin ∧ a_lin ≤ (M_nat : ℤ) := by
      rw [abs_le] at hab
      exact ⟨by exact_mod_cast hab.1, by exact_mod_cast hab.2⟩
    exact Finset.mem_Icc.mpr hab_int
  have hcramer : a_lin * pk k + b_lin * (qk k : ℤ) = rk k := by
    have h1 : a_lin * pk k + b_lin * (qk k : ℤ) = (σ * σ) * rk k := by
      dsimp [a_lin, b_lin, σ]; ring
    rw [h1, hσ_sq, one_mul]
  have hqk_pos : (0 : ℝ) < (qk k : ℝ) := by
    dsimp [qk]; exact Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one (cfSeq α hα k).hq)
  have herr_b : |(2 * β - (a_lin : ℝ) * α) - (b_lin : ℝ)| ≤
      (|dk k| + (M_nat : ℝ) * |(qk k : ℝ) * α - (pk k : ℝ)|) / (qk k : ℝ) := by
    have hc_real : (a_lin : ℝ) * (pk k : ℝ) + (b_lin : ℝ) * (qk k : ℝ) = (rk k : ℝ) := by
      exact_mod_cast hcramer
    have hident : (2 * β - (a_lin : ℝ) * α) - (b_lin : ℝ) =
        (dk k - (a_lin : ℝ) * ((qk k : ℝ) * α - (pk k : ℝ))) / (qk k : ℝ) := by
      rw [eq_div_iff hqk_pos.ne']
      dsimp [dk]
      linear_combination -hc_real
    rw [hident, abs_div, abs_of_pos hqk_pos]
    refine div_le_div_of_nonneg_right ?_ hqk_pos.le
    have htri := abs_sub (dk k) ((a_lin : ℝ) * ((qk k : ℝ) * α - (pk k : ℝ)))
    rw [abs_mul] at htri
    have halin_le : |(a_lin : ℝ)| ≤ (M_nat : ℝ) := by
      have hi := Finset.mem_Icc.mp halin_mem
      rw [abs_le]
      exact ⟨by exact_mod_cast hi.1, by exact_mod_cast hi.2⟩
    have hmul_le : |(a_lin : ℝ)| * |(qk k : ℝ) * α - (pk k : ℝ)| ≤
        (M_nat : ℝ) * |(qk k : ℝ) * α - (pk k : ℝ)| :=
      mul_le_mul_of_nonneg_right halin_le (abs_nonneg _)
    linarith
  have hdk_le1 : |dk k| ≤ 1 := by
    have hk_d8 : K_d8 ≤ k := by dsimp [K₁] at hk_K₁; omega
    linarith [(hK_d8 k hk_d8).le]
  have hpq_le1 : |(qk k : ℝ) * α - (pk k : ℝ)| ≤ 1 := by
    have h1 := (cfSeq_step_rel α hα k).2.2.2
    have hqn_ge1 : (1 : ℝ) ≤ (qk (k + 1) : ℝ) :=
      by exact_mod_cast (cfSeq α hα (k + 1)).hq
    have hdiv_le1 : 1 / (qk (k + 1) : ℝ) ≤ 1 := div_le_one_of_le₀ hqn_ge1 (by norm_num)
    exact le_trans h1.le hdiv_le1
  have herr_lt_gap : |(2 * β - (a_lin : ℝ) * α) - (b_lin : ℝ)| < ε_gap := by
    have hnum : |dk k| + (M_nat : ℝ) * |(qk k : ℝ) * α - (pk k : ℝ)| ≤ 1 + (M_nat : ℝ) := by
      have hM_nn : (0 : ℝ) ≤ (M_nat : ℝ) := Nat.cast_nonneg M_nat
      nlinarith
    have hle1 : (|dk k| + (M_nat : ℝ) * |(qk k : ℝ) * α - (pk k : ℝ)|) / (qk k : ℝ) ≤
        (1 + (M_nat : ℝ)) / (qk k : ℝ) :=
      div_le_div_of_nonneg_right hnum hqk_pos.le
    have hq_gt : (2 * (1 + (M_nat : ℝ))) / ε_gap < (qk k : ℝ) := by
      have hqf : Q_final ≤ qk k := hK_fin k hk_fin
      have hceil := Nat.le_ceil ((2 * (1 + (M_nat : ℝ))) / ε_gap)
      have hlt : ((⌈(2 * (1 + (M_nat : ℝ))) / ε_gap⌉₊ : ℕ) : ℝ) < (qk k : ℝ) := by
        exact_mod_cast (show ⌈(2 * (1 + (M_nat : ℝ))) / ε_gap⌉₊ < qk k by dsimp [Q_final] at hqf; omega)
      exact lt_of_le_of_lt hceil hlt
    have hlt2 : (1 + (M_nat : ℝ)) / (qk k : ℝ) < ε_gap / 2 := by
      rw [div_lt_div_iff₀ hqk_pos two_pos]
      have hm := (div_lt_iff₀ hε_gap_pos).mp hq_gt
      linarith
    linarith
  have hgap_le : ε_gap ≤ |(2 * β - (a_lin : ℝ) * α) - (b_lin : ℝ)| := by
    have hmin_le : ε_gap ≤ distInt a_lin :=
      Finset.min'_le gaps (distInt a_lin) (Finset.mem_image_of_mem distInt halin_mem)
    exact le_trans hmin_le (nearest_int_err_minimal (2 * β - (a_lin : ℝ) * α) b_lin)
  linarith

/-! ### Instantiation on the Hypotenuse-`65` Two-Frequency Integer Family -/

/-- First hypotenuse-`65` rotation frequency `α_1 = (π - arctan(56 / 33)) / (2π)`. -/
def alpha1 : ℝ := (Real.pi - Real.arctan (56 / 33)) / (2 * Real.pi)

/-- Second hypotenuse-`65` rotation frequency `α_2 = - arctan(16 / 63) / (2π)`. -/
def alpha2 : ℝ := - Real.arctan (16 / 63) / (2 * Real.pi)

lemma cos_sin_two_pi_alpha1 :
    Real.cos (2 * Real.pi * alpha1) = -33 / 65 ∧
    Real.sin (2 * Real.pi * alpha1) = 56 / 65 := by
  set φ : ℝ := Real.arctan (56 / 33 : ℝ)
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hang : 2 * Real.pi * alpha1 = Real.pi - φ := by
    dsimp [alpha1, φ]; field_simp [hpi]
  have hcos_pos : 0 < Real.cos φ := Real.cos_arctan_pos _
  have hcos_sq : Real.cos φ ^ 2 = (33 / 65 : ℝ) ^ 2 := by
    rw [Real.cos_sq_arctan]; norm_num
  have hcos_val : Real.cos φ = 33 / 65 := by
    have h1 := (sq_eq_sq₀ hcos_pos.le (by norm_num)).mp hcos_sq
    exact h1
  have hsin_val : Real.sin φ = 56 / 65 := by
    have htan : Real.tan φ = 56 / 33 := Real.tan_arctan _
    rw [Real.tan_eq_sin_div_cos, hcos_val] at htan
    linarith [(div_eq_iff (by norm_num : (33 / 65 : ℝ) ≠ 0)).mp htan]
  rw [hang, Real.cos_pi_sub, Real.sin_pi_sub, hcos_val, hsin_val]
  norm_num

lemma cos_sin_two_pi_alpha2 :
    Real.cos (2 * Real.pi * alpha2) = 63 / 65 ∧
    Real.sin (2 * Real.pi * alpha2) = -16 / 65 := by
  set ψ : ℝ := Real.arctan (16 / 63 : ℝ)
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hang : 2 * Real.pi * alpha2 = -ψ := by
    dsimp [alpha2, ψ]; field_simp [hpi]
  have hcos_pos : 0 < Real.cos ψ := Real.cos_arctan_pos _
  have hcos_sq : Real.cos ψ ^ 2 = (63 / 65 : ℝ) ^ 2 := by
    rw [Real.cos_sq_arctan]; norm_num
  have hcos_val : Real.cos ψ = 63 / 65 :=
    (sq_eq_sq₀ hcos_pos.le (by norm_num)).mp hcos_sq
  have hsin_val : Real.sin ψ = 16 / 65 := by
    have htan : Real.tan ψ = 16 / 63 := Real.tan_arctan _
    rw [Real.tan_eq_sin_div_cos, hcos_val] at htan
    linarith [(div_eq_iff (by norm_num : (63 / 65 : ℝ) ≠ 0)).mp htan]
  rw [hang, Real.cos_neg, Real.sin_neg, hcos_val, hsin_val]
  norm_num

lemma g1Pow_eq_trig (n : ℕ) :
    ((g1Pow n).1 : ℝ) = (65 : ℝ) ^ n * Real.cos (2 * Real.pi * (n : ℝ) * alpha1) ∧
    ((g1Pow n).2 : ℝ) = (65 : ℝ) ^ n * Real.sin (2 * Real.pi * (n : ℝ) * alpha1) := by
  induction n with
  | zero => simp [g1Pow]
  | succ n ih =>
    obtain ⟨hc1, hs1⟩ := cos_sin_two_pi_alpha1
    have hang : 2 * Real.pi * ((n + 1 : ℕ) : ℝ) * alpha1 =
        (2 * Real.pi * (n : ℝ) * alpha1) + (2 * Real.pi * alpha1) := by push_cast; ring
    simp only [g1Pow, Int.cast_sub, Int.cast_mul, Int.cast_neg, Int.cast_ofNat,
      ih.1, ih.2, pow_succ, hang, Real.cos_add, Real.sin_add, hc1, hs1]
    constructor <;> ring

lemma g2Pow_eq_trig (n : ℕ) :
    ((g2Pow n).1 : ℝ) = (65 : ℝ) ^ n * Real.cos (2 * Real.pi * (n : ℝ) * alpha2) ∧
    ((g2Pow n).2 : ℝ) = (65 : ℝ) ^ n * Real.sin (2 * Real.pi * (n : ℝ) * alpha2) := by
  induction n with
  | zero => simp [g2Pow]
  | succ n ih =>
    obtain ⟨hc2, hs2⟩ := cos_sin_two_pi_alpha2
    have hang : 2 * Real.pi * ((n + 1 : ℕ) : ℝ) * alpha2 =
        (2 * Real.pi * (n : ℝ) * alpha2) + (2 * Real.pi * alpha2) := by push_cast; ring
    simp only [g2Pow, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_ofNat,
      ih.1, ih.2, pow_succ, hang, Real.cos_add, Real.sin_add, hc2, hs2]
    constructor <;> ring

theorem irrational_alpha1 : Irrational alpha1 := by
  rw [irrational_iff_ne_rational]
  intro p q hq0 hEq
  let k : ℕ := q.natAbs
  have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hq0)
  have hmul : (q : ℝ) * alpha1 = (p : ℝ) := by
    have hqr : (q : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hq0
    rw [hEq, mul_div_cancel₀ _ hqr]
  obtain ⟨m, hm⟩ : ∃ m : ℤ, (k : ℝ) * alpha1 = (m : ℝ) := by
    rcases Int.natAbs_eq q with hpos | hneg
    · refine ⟨p, ?_⟩
      have : (q : ℝ) = (k : ℝ) := by
        dsimp [k]; rw [congrArg (Int.cast (R := ℝ)) hpos, Int.cast_natCast]
      rwa [← this]
    · refine ⟨-p, ?_⟩
      have : (q : ℝ) = -(k : ℝ) := by
        dsimp [k]; rw [congrArg (Int.cast (R := ℝ)) hneg, Int.cast_neg, Int.cast_natCast]
      rw [this] at hmul; push_cast; linarith
  have him := (g1Pow_eq_trig k).2
  have hsin0 : Real.sin (2 * Real.pi * (k : ℝ) * alpha1) = 0 := by
    have : 2 * Real.pi * (k : ℝ) * alpha1 = 0 + (m : ℝ) * (2 * Real.pi) := by
      linear_combination (2 * Real.pi) * hm
    rw [this, Real.sin_add_int_mul_two_pi, Real.sin_zero]
  rw [hsin0, mul_zero] at him
  exact g1Pow_im_ne_zero hk1 (by exact_mod_cast him)

private lemma mod5_no_linear_rel (r1 i1 : ℤ)
    (h0 : -2016 * r1 + 3713 * i1 = 0)
    (hm5 : (r1 % 5 = 2 ∧ i1 % 5 = 1) ∨ (r1 % 5 = 3 ∧ i1 % 5 = 4)) : False := by
  have hmod : ((-2016 % 5) * (r1 % 5) % 5 + (3713 % 5) * (i1 % 5) % 5) % 5 = 0 := by
    rw [← Int.mul_emod, ← Int.mul_emod, ← Int.add_emod, h0]
    rfl
  rcases hm5 with ⟨hr, hi⟩ | ⟨hr, hi⟩
  · rw [hr, hi] at hmod; norm_num at hmod
  · rw [hr, hi] at hmod; norm_num at hmod

/-- Elementary `(mod 5, mod 13)` proof that `2 * alpha2 ∉ ℤ * alpha1 + ℤ`. -/
theorem two_mul_alpha2_not_mem_span_alpha1 :
    ∀ a b : ℤ, 2 * alpha2 ≠ (a : ℝ) * alpha1 + (b : ℝ) := by
  intro a b heq
  rcases le_or_gt 0 a with ha_nonneg | ha_neg
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, a = (m : ℤ) := ⟨Int.toNat a, (Int.toNat_of_nonneg ha_nonneg).symm⟩
    have hcos_eq : Real.cos (2 * Real.pi * (2 : ℕ) * alpha2) =
        Real.cos (2 * Real.pi * (m : ℝ) * alpha1) := by
      have hang : 2 * Real.pi * (2 : ℕ) * alpha2 =
          2 * Real.pi * (m : ℝ) * alpha1 + (b : ℝ) * (2 * Real.pi) := by
        push_cast at heq ⊢; linear_combination (2 * Real.pi) * heq
      rw [hang, Real.cos_add_int_mul_two_pi]
    have hsin_eq : Real.sin (2 * Real.pi * (2 : ℕ) * alpha2) =
        Real.sin (2 * Real.pi * (m : ℝ) * alpha1) := by
      have hang : 2 * Real.pi * (2 : ℕ) * alpha2 =
          2 * Real.pi * (m : ℝ) * alpha1 + (b : ℝ) * (2 * Real.pi) := by
        push_cast at heq ⊢; linear_combination (2 * Real.pi) * heq
      rw [hang, Real.sin_add_int_mul_two_pi]
    -- Multiply by 65^m * 65^2
    have hre_int : (65 : ℤ) ^ m * (g2Pow 2).1 = (65 : ℤ) ^ 2 * (g1Pow m).1 := by
      have hr : (((65 : ℤ) ^ m * (g2Pow 2).1 : ℤ) : ℝ) = (((65 : ℤ) ^ 2 * (g1Pow m).1 : ℤ) : ℝ) := by
        push_cast
        rw [(g2Pow_eq_trig 2).1, (g1Pow_eq_trig m).1, hcos_eq]
        ring
      exact_mod_cast hr
    have him_int : (65 : ℤ) ^ m * (g2Pow 2).2 = (65 : ℤ) ^ 2 * (g1Pow m).2 := by
      have hr : (((65 : ℤ) ^ m * (g2Pow 2).2 : ℤ) : ℝ) = (((65 : ℤ) ^ 2 * (g1Pow m).2 : ℤ) : ℝ) := by
        push_cast
        rw [(g2Pow_eq_trig 2).2, (g1Pow_eq_trig m).2, hsin_eq]
        ring
      exact_mod_cast hr
    rcases m with _ | _ | _ | k
    · norm_num [g2Pow, g1Pow] at him_int
    · norm_num [g2Pow, g1Pow] at hre_int
    · norm_num [g2Pow, g1Pow] at hre_int
    · have hpow : (65 : ℤ) ^ (k + 3) = (65 : ℤ) ^ 2 * (65 * (65 : ℤ) ^ k) := by ring
      rw [hpow, mul_assoc] at him_int
      have hcancel : 65 * (65 : ℤ) ^ k * (g2Pow 2).2 = (g1Pow (k + 3)).2 :=
        mul_left_cancel₀ (by norm_num : (65 : ℤ) ^ 2 ≠ 0) him_int
      have hmod5 : (g1Pow (k + 3)).2 % 5 = 0 := by
        rw [← hcancel]
        have : 65 * (65 : ℤ) ^ k * (g2Pow 2).2 = 5 * (13 * (65 : ℤ) ^ k * (g2Pow 2).2) := by ring
        rw [this]
        omega
      have hm5 := g1Pow_mod5 (k + 3) (by omega)
      generalize (g1Pow (k + 3)).2 = i1_k at hmod5 hm5
      rcases hm5 with ⟨_, h2⟩ | ⟨_, h2⟩ <;> omega
  · obtain ⟨m, hm1, rfl⟩ : ∃ m : ℕ, 1 ≤ m ∧ a = - (m : ℤ) :=
      ⟨Int.toNat (-a), by omega, by have := Int.toNat_of_nonneg (by omega : 0 ≤ -a); omega⟩
    have hsin_sum : Real.sin (2 * Real.pi * (2 : ℕ) * alpha2 + 2 * Real.pi * (m : ℝ) * alpha1) = 0 := by
      have hang : 2 * Real.pi * (2 : ℕ) * alpha2 + 2 * Real.pi * (m : ℝ) * alpha1 =
          0 + (b : ℝ) * (2 * Real.pi) := by
        push_cast at heq ⊢; linear_combination (2 * Real.pi) * heq
      rw [hang, Real.sin_add_int_mul_two_pi, Real.sin_zero]
    rw [Real.sin_add] at hsin_sum
    have hprod_int : (g2Pow 2).2 * (g1Pow m).1 + (g2Pow 2).1 * (g1Pow m).2 = 0 := by
      have hr : (((g2Pow 2).2 * (g1Pow m).1 + (g2Pow 2).1 * (g1Pow m).2 : ℤ) : ℝ) = 0 := by
        push_cast
        rw [(g2Pow_eq_trig 2).1, (g2Pow_eq_trig 2).2, (g1Pow_eq_trig m).1, (g1Pow_eq_trig m).2]
        have hfac : ((65 : ℝ) ^ 2 * Real.sin (2 * Real.pi * (2 : ℕ) * alpha2)) *
            ((65 : ℝ) ^ m * Real.cos (2 * Real.pi * (m : ℝ) * alpha1)) +
            ((65 : ℝ) ^ 2 * Real.cos (2 * Real.pi * (2 : ℕ) * alpha2)) *
            ((65 : ℝ) ^ m * Real.sin (2 * Real.pi * (m : ℝ) * alpha1)) =
            (65 : ℝ) ^ 2 * (65 : ℝ) ^ m *
              (Real.sin (2 * Real.pi * (2 : ℕ) * alpha2) * Real.cos (2 * Real.pi * (m : ℝ) * alpha1) +
                Real.cos (2 * Real.pi * (2 : ℕ) * alpha2) * Real.sin (2 * Real.pi * (m : ℝ) * alpha1)) := by
          ring
        rw [hfac, hsin_sum, mul_zero]
      exact_mod_cast hr
    have hg2_2_1 : (g2Pow 2).1 = 3713 := rfl
    have hg2_2_2 : (g2Pow 2).2 = -2016 := rfl
    rw [hg2_2_1, hg2_2_2] at hprod_int
    exact mod5_no_linear_rel (g1Pow m).1 (g1Pow m).2 hprod_int (g1Pow_mod5 m hm1)

/-- **Corollary 2b (`order8_hypotenuse65_mixed_not_eventually_nonneg`):**
For **every** integer `A ≥ 1` and **every** nonzero integer `B_2 ≠ 0` (even e.g. `A = 65, B_2 = 1`
where `(B_2 / 65) / A = 1 / 4225 ≪ π`), the Order-8 integer multi-frequency sequence
`u_n = A * n * (65^n - Re(γ_1^n)) + B_2 * Im(γ_2^n)` fails `UltimatePositivity` unconditionally. -/
theorem order8_hypotenuse65_mixed_not_eventually_nonneg
    {A B₂ : ℤ} (hA : 1 ≤ A) (hB₂ : B₂ ≠ 0) :
    ¬ (∀ᶠ (n : ℕ) in Filter.atTop,
        (0 : ℤ) ≤ A * (n : ℤ) * ((65 : ℤ) ^ n - (g1Pow n).1) + B₂ * (g2Pow n).2) := by
  intro hEv
  have hEv_real : ∀ᶠ (n : ℕ) in Filter.atTop,
      0 ≤ (65 : ℝ) ^ n * (((A : ℝ) * (n : ℝ) + 0) * (1 - Real.cos (2 * Real.pi * (n : ℝ) * alpha1)) +
        (B₂ : ℝ) * Real.sin (2 * Real.pi * (n : ℝ) * alpha2)) := by
    filter_upwards [hEv] with n hn
    have hcast : (0 : ℝ) ≤ (((A * (n : ℤ) * ((65 : ℤ) ^ n - (g1Pow n).1) + B₂ * (g2Pow n).2 : ℤ)) : ℝ) := by
      exact_mod_cast hn
    push_cast at hcast
    rw [(g1Pow_eq_trig n).1, (g2Pow_eq_trig n).2] at hcast
    linarith [show (A : ℝ) * (n : ℝ) * ((65 : ℝ) ^ n - (65 : ℝ) ^ n * Real.cos (2 * Real.pi * (n : ℝ) * alpha1)) +
        (B₂ : ℝ) * ((65 : ℝ) ^ n * Real.sin (2 * Real.pi * (n : ℝ) * alpha2)) =
      (65 : ℝ) ^ n * (((A : ℝ) * (n : ℝ) + 0) * (1 - Real.cos (2 * Real.pi * (n : ℝ) * alpha1)) +
        (B₂ : ℝ) * Real.sin (2 * Real.pi * (n : ℝ) * alpha2)) by ring]
  have hA_pos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast (show (0 : ℤ) < A by omega)
  have hB_ne : (B₂ : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hB₂
  exact mixed_degree_not_eventually_nonneg_of_two_beta_not_mem_span
    (by norm_num) hA_pos hB_ne irrational_alpha1 two_mul_alpha2_not_mem_span_alpha1 hEv_real

/-! ## 5. Equal-Degree Order-10 Simultaneous Quadratic Diophantine Shield -/

/-- General Order-10 (two degree-1 critical pairs, `dominantCount = 2 + 4 + 4 = 10`) sequence:
`R^n * ∑_{j=1}^2 ((A_j * n + C_j) * (1 - cos(2π(n α_j - β_j))) + B_j * sin(2π(n α_j - β_j)))`. -/
def order10CritSeq (R A₁ B₁ C₁ α₁ β₁ A₂ B₂ C₂ α₂ β₂ : ℝ) (n : ℕ) : ℝ :=
  R ^ n *
    (((A₁ * (n : ℝ) + C₁) * (1 - Real.cos (2 * Real.pi * ((n : ℝ) * α₁ - β₁))) +
        B₁ * Real.sin (2 * Real.pi * ((n : ℝ) * α₁ - β₁))) +
     ((A₂ * (n : ℝ) + C₂) * (1 - Real.cos (2 * Real.pi * ((n : ℝ) * α₂ - β₂))) +
        B₂ * Real.sin (2 * Real.pi * ((n : ℝ) * α₂ - β₂))))

private lemma single_pair_complete_square_lower {W : ℝ} (hW : 0 < W) (B θ : ℝ) :
    - (B ^ 2 / (2 * W)) ≤ W * (1 - Real.cos (2 * θ)) + B * Real.sin (2 * θ) := by
  rw [Real.cos_two_mul', Real.sin_two_mul]
  have hsq1 : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  have hid : W * (1 - (1 - 2 * Real.sin θ ^ 2)) + B * (2 * Real.sin θ * Real.cos θ) +
      B ^ 2 / (2 * W) =
      2 * W * (Real.sin θ + (B * Real.cos θ) / (2 * W)) ^ 2 +
        (B ^ 2 * (1 - Real.cos θ ^ 2)) / (2 * W) := by
    field_simp [hW.ne']; ring
  have hsin_sq_nn : 0 ≤ 1 - Real.cos θ ^ 2 := by linarith [sq_nonneg (Real.sin θ), hsq1]
  have hterm1 : 0 ≤ 2 * W * (Real.sin θ + (B * Real.cos θ) / (2 * W)) ^ 2 := by positivity
  have hterm2 : 0 ≤ (B ^ 2 * (1 - Real.cos θ ^ 2)) / (2 * W) :=
    div_nonneg (mul_nonneg (sq_nonneg B) hsin_sq_nn) (by positivity)
  have hrew : W * (1 - (Real.cos θ ^ 2 - Real.sin θ ^ 2)) =
      W * (1 - (1 - 2 * Real.sin θ ^ 2)) := by linear_combination (-W) * hsq1
  rw [hrew]
  linarith

private lemma single_pair_sin_bound_of_lt {W K : ℝ} (hW : 0 < W) (hK : 0 ≤ K) (B y : ℝ)
    (hlt : W * (1 - Real.cos (2 * Real.pi * y)) + B * Real.sin (2 * Real.pi * y) < K) :
    ∃ m : ℤ, |y - (m : ℝ)| ≤ (|B| + Real.sqrt (B ^ 2 + 2 * W * K)) / (4 * W) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  let m : ℤ := ⌊y + 1 / 2⌋
  let δ : ℝ := y - (m : ℝ)
  have hδ_lo : - (1 / 2 : ℝ) ≤ δ := by
    dsimp [δ, m]; linarith [Int.floor_le (y + 1 / 2)]
  have hδ_hi : δ ≤ 1 / 2 := by
    dsimp [δ, m]; linarith [Int.lt_floor_add_one (y + 1 / 2)]
  have hδ_abs : |δ| ≤ 1 / 2 := abs_le.mpr ⟨hδ_lo, hδ_hi⟩
  have hang : 2 * Real.pi * y = 2 * (Real.pi * δ) + (m : ℝ) * (2 * Real.pi) := by
    dsimp [δ]; ring
  rw [hang, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi,
    Real.cos_two_mul', Real.sin_two_mul] at hlt
  have hsq1 := Real.cos_sq_add_sin_sq (Real.pi * δ)
  have hrew : W * (1 - (Real.cos (Real.pi * δ) ^ 2 - Real.sin (Real.pi * δ) ^ 2)) =
      2 * W * Real.sin (Real.pi * δ) ^ 2 := by linear_combination (-W) * hsq1
  rw [hrew] at hlt
  set s : ℝ := |Real.sin (Real.pi * δ)|
  have hcos_abs : |Real.cos (Real.pi * δ)| ≤ 1 := Real.abs_cos_le_one _
  have hcross : -(2 * |B| * s) ≤ B * (2 * Real.sin (Real.pi * δ) * Real.cos (Real.pi * δ)) := by
    have habs : |B * (2 * Real.sin (Real.pi * δ) * Real.cos (Real.pi * δ))| ≤ 2 * |B| * s := by
      have h1 : |B * (2 * Real.sin (Real.pi * δ) * Real.cos (Real.pi * δ))| =
          2 * |B| * s * |Real.cos (Real.pi * δ)| := by
        dsimp [s]
        simp only [abs_mul, abs_two]
        ring
      rw [h1]
      exact mul_le_of_le_one_right (by positivity) hcos_abs
    linarith [neg_abs_le (B * (2 * Real.sin (Real.pi * δ) * Real.cos (Real.pi * δ)))]
  have h2Ws_sq : (2 * W * s - |B|) ^ 2 < B ^ 2 + 2 * W * K := by
    have hs2 : s ^ 2 = Real.sin (Real.pi * δ) ^ 2 := sq_abs _
    have habs2 : |B| ^ 2 = B ^ 2 := sq_abs B
    have hexp : (2 * W * s - |B|) ^ 2 =
        2 * W * (2 * W * Real.sin (Real.pi * δ) ^ 2 - 2 * |B| * s) + B ^ 2 := by
      calc
        (2 * W * s - |B|) ^ 2 = 4 * W ^ 2 * s ^ 2 - 4 * W * |B| * s + |B| ^ 2 := by ring
        _ = 2 * W * (2 * W * Real.sin (Real.pi * δ) ^ 2 - 2 * |B| * s) + B ^ 2 := by
          rw [hs2, habs2]; ring
    have hmulW : 2 * W * (2 * W * Real.sin (Real.pi * δ) ^ 2 - 2 * |B| * s) < 2 * W * K :=
      mul_lt_mul_of_pos_left (by linarith) (by positivity)
    linarith
  have h2Ws_le : 2 * W * s ≤ |B| + Real.sqrt (B ^ 2 + 2 * W * K) := by
    have hrt_sq : Real.sqrt (B ^ 2 + 2 * W * K) ^ 2 = B ^ 2 + 2 * W * K :=
      Real.sq_sqrt (by positivity)
    by_contra hgt
    push Not at hgt
    have hsub_gt : Real.sqrt (B ^ 2 + 2 * W * K) < 2 * W * s - |B| := by linarith
    have hrt_nn : 0 ≤ Real.sqrt (B ^ 2 + 2 * W * K) := Real.sqrt_nonneg _
    have hsq_lt : Real.sqrt (B ^ 2 + 2 * W * K) ^ 2 < (2 * W * s - |B|) ^ 2 := by
      nlinarith
    linarith
  -- Jordan's inequality on [0, π/2]: 2 * |δ| ≤ |sin(π * δ)| = s
  have hjordan : 2 * |δ| ≤ s := by
    have hsin_abs : s = Real.sin (Real.pi * |δ|) := by
      dsimp [s]
      rcases le_or_gt 0 δ with hnn | hneg
      · rw [abs_of_nonneg hnn]
        have hpos_sin : 0 ≤ Real.sin (Real.pi * δ) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith)
        exact abs_of_nonneg hpos_sin
      · rw [abs_of_neg hneg]
        have hang_neg : Real.pi * δ = -(Real.pi * (-δ)) := by ring
        rw [hang_neg, Real.sin_neg, abs_neg]
        have hpos_sin : 0 ≤ Real.sin (Real.pi * (-δ)) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith) (by nlinarith)
        exact abs_of_nonneg hpos_sin
    rw [hsin_abs]
    have hj := Real.mul_le_sin (by positivity : 0 ≤ Real.pi * |δ|) (by nlinarith : Real.pi * |δ| ≤ Real.pi / 2)
    have hsimp : 2 / Real.pi * (Real.pi * |δ|) = 2 * |δ| := by field_simp [hpi.ne']
    linarith
  refine ⟨m, ?_⟩
  change |δ| ≤ _
  rw [le_div_iff₀ (by positivity : 0 < 4 * W)]
  nlinarith

/-- **Theorem 3a (`order10_neg_implies_simultaneous_inv_n_approx`):**
For any Order-10 two-pair critical sequence (`R > 0`, `0 < W₁ := A₁ * n + C₁`,
`0 < W₂ := A₂ * n + C₂`), strict negativity `order10CritSeq ... n < 0` forces **both** frequencies
simultaneously into `O(1 / n)` rational neighborhoods:
`|n * α₁ - β₁ - m₁| ≤ (|B₁| + √(B₁² + B₂² * (W₁ / W₂))) / (4 * W₁)` and
`|n * α₂ - β₂ - m₂| ≤ (|B₂| + √(B₂² + B₁² * (W₂ / W₁))) / (4 * W₂)`. -/
theorem order10_neg_implies_simultaneous_inv_n_approx
    {R A₁ B₁ C₁ α₁ β₁ A₂ B₂ C₂ α₂ β₂ : ℝ} {n : ℕ}
    (hR : 0 < R) (hW₁ : 0 < A₁ * (n : ℝ) + C₁) (hW₂ : 0 < A₂ * (n : ℝ) + C₂)
    (hneg : order10CritSeq R A₁ B₁ C₁ α₁ β₁ A₂ B₂ C₂ α₂ β₂ n < 0) :
    (∃ m₁ : ℤ,
      |((n : ℝ) * α₁ - β₁) - (m₁ : ℝ)| ≤
        (|B₁| + Real.sqrt (B₁ ^ 2 + B₂ ^ 2 * ((A₁ * (n : ℝ) + C₁) / (A₂ * (n : ℝ) + C₂)))) /
          (4 * (A₁ * (n : ℝ) + C₁))) ∧
    (∃ m₂ : ℤ,
      |((n : ℝ) * α₂ - β₂) - (m₂ : ℝ)| ≤
        (|B₂| + Real.sqrt (B₂ ^ 2 + B₁ ^ 2 * ((A₂ * (n : ℝ) + C₂) / (A₁ * (n : ℝ) + C₁)))) /
          (4 * (A₂ * (n : ℝ) + C₂))) := by
  have hRn : 0 < R ^ n := pow_pos hR n
  unfold order10CritSeq at hneg
  have hsum_neg :
      ((A₁ * (n : ℝ) + C₁) * (1 - Real.cos (2 * Real.pi * ((n : ℝ) * α₁ - β₁))) +
          B₁ * Real.sin (2 * Real.pi * ((n : ℝ) * α₁ - β₁))) +
       ((A₂ * (n : ℝ) + C₂) * (1 - Real.cos (2 * Real.pi * ((n : ℝ) * α₂ - β₂))) +
          B₂ * Real.sin (2 * Real.pi * ((n : ℝ) * α₂ - β₂))) < 0 := by
    by_contra hGe
    push Not at hGe
    linarith [mul_nonneg hRn.le hGe]
  have hlb₂ := single_pair_complete_square_lower hW₂ B₂ (Real.pi * ((n : ℝ) * α₂ - β₂))
  have hlb₁ := single_pair_complete_square_lower hW₁ B₁ (Real.pi * ((n : ℝ) * α₁ - β₁))
  have hang₁ : 2 * (Real.pi * ((n : ℝ) * α₁ - β₁)) = 2 * Real.pi * ((n : ℝ) * α₁ - β₁) := by ring
  have hang₂ : 2 * (Real.pi * ((n : ℝ) * α₂ - β₂)) = 2 * Real.pi * ((n : ℝ) * α₂ - β₂) := by ring
  rw [hang₂] at hlb₂
  rw [hang₁] at hlb₁
  have hlt₁ : (A₁ * (n : ℝ) + C₁) * (1 - Real.cos (2 * Real.pi * ((n : ℝ) * α₁ - β₁))) +
      B₁ * Real.sin (2 * Real.pi * ((n : ℝ) * α₁ - β₁)) <
      B₂ ^ 2 / (2 * (A₂ * (n : ℝ) + C₂)) := by linarith
  have hlt₂ : (A₂ * (n : ℝ) + C₂) * (1 - Real.cos (2 * Real.pi * ((n : ℝ) * α₂ - β₂))) +
      B₂ * Real.sin (2 * Real.pi * ((n : ℝ) * α₂ - β₂)) <
      B₁ ^ 2 / (2 * (A₁ * (n : ℝ) + C₁)) := by linarith
  obtain ⟨m₁, hm₁⟩ := single_pair_sin_bound_of_lt hW₁ (by positivity) B₁ ((n : ℝ) * α₁ - β₁) hlt₁
  obtain ⟨m₂, hm₂⟩ := single_pair_sin_bound_of_lt hW₂ (by positivity) B₂ ((n : ℝ) * α₂ - β₂) hlt₂
  have hrew₁ : 2 * (A₁ * (n : ℝ) + C₁) * (B₂ ^ 2 / (2 * (A₂ * (n : ℝ) + C₂))) =
      B₂ ^ 2 * ((A₁ * (n : ℝ) + C₁) / (A₂ * (n : ℝ) + C₂)) := by
    field_simp [hW₂.ne']
  have hrew₂ : 2 * (A₂ * (n : ℝ) + C₂) * (B₁ ^ 2 / (2 * (A₁ * (n : ℝ) + C₁))) =
      B₁ ^ 2 * ((A₂ * (n : ℝ) + C₂) / (A₁ * (n : ℝ) + C₁)) := by
    field_simp [hW₁.ne']
  rw [hrew₁] at hm₁
  rw [hrew₂] at hm₂
  exact ⟨⟨m₁, hm₁⟩, ⟨m₂, hm₂⟩⟩

/-- **Theorem 3b (`order10_eventually_nonneg_of_simultaneous_lower_bound`):**
Whenever `(α₁, α₂)` eventually escapes simultaneous `O(1 / n)` rational boxes (i.e., for some
explicit `1 / n` radius `D_shield`, every large `n` has either `|n * α₁ - β₁ - m₁| > D_shield / n`
for all `m₁ : ℤ` or `|n * α₂ - β₂ - m₂| > D_shield / n` for all `m₂ : ℤ`), `order10CritSeq`
satisfies `UltimatePositivity` (`∀ᶠ n in Filter.atTop, 0 ≤ u(n)`). -/
theorem order10_eventually_nonneg_of_simultaneous_lower_bound
    {R A₁ B₁ C₁ α₁ β₁ A₂ B₂ C₂ α₂ β₂ : ℝ}
    (hR : 0 < R) (hA₁ : 0 < A₁) (hA₂ : 0 < A₂)
    (hShield : ∀ᶠ (n : ℕ) in Filter.atTop,
      (∀ m₁ : ℤ,
        (|B₁| + Real.sqrt (B₁ ^ 2 + 4 * B₂ ^ 2 * (A₁ / A₂))) / (2 * A₁ * (n : ℝ)) <
          |((n : ℝ) * α₁ - β₁) - (m₁ : ℝ)|) ∨
      (∀ m₂ : ℤ,
        (|B₂| + Real.sqrt (B₂ ^ 2 + 4 * B₁ ^ 2 * (A₂ / A₁))) / (2 * A₂ * (n : ℝ)) <
          |((n : ℝ) * α₂ - β₂) - (m₂ : ℝ)|)) :
    ∀ᶠ (n : ℕ) in Filter.atTop,
      0 ≤ order10CritSeq R A₁ B₁ C₁ α₁ β₁ A₂ B₂ C₂ α₂ β₂ n := by
  -- For n large enough, (1/2) * A_j * n ≤ A_j * n + C_j ≤ 2 * A_j * n
  have hEvW₁ : ∀ᶠ n : ℕ in Filter.atTop,
      (1 / 2 : ℝ) * A₁ * (n : ℝ) ≤ A₁ * (n : ℝ) + C₁ ∧
      A₁ * (n : ℝ) + C₁ ≤ 2 * A₁ * (n : ℝ) ∧ 1 ≤ n := by
    rw [Filter.eventually_atTop]
    refine ⟨max 1 (⌈2 * |C₁| / A₁⌉₊ + 1), fun n hn => ?_⟩
    have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
    have hge : ⌈2 * |C₁| / A₁⌉₊ ≤ n := by
      have := le_trans (le_max_right _ _) hn
      omega
    have hceil : 2 * |C₁| / A₁ ≤ (n : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast hge)
    have hC : 2 * |C₁| ≤ (n : ℝ) * A₁ := (div_le_iff₀ hA₁).mp hceil
    exact ⟨by nlinarith [neg_abs_le C₁], by nlinarith [le_abs_self C₁], hn1⟩
  have hEvW₂ : ∀ᶠ n : ℕ in Filter.atTop,
      (1 / 2 : ℝ) * A₂ * (n : ℝ) ≤ A₂ * (n : ℝ) + C₂ ∧
      A₂ * (n : ℝ) + C₂ ≤ 2 * A₂ * (n : ℝ) := by
    rw [Filter.eventually_atTop]
    refine ⟨⌈2 * |C₂| / A₂⌉₊ + 1, fun n hn => ?_⟩
    have hceil : 2 * |C₂| / A₂ ≤ (n : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast (show ⌈2 * |C₂| / A₂⌉₊ ≤ n by omega))
    have hC : 2 * |C₂| ≤ (n : ℝ) * A₂ := (div_le_iff₀ hA₂).mp hceil
    exact ⟨by nlinarith [neg_abs_le C₂], by nlinarith [le_abs_self C₂]⟩
  filter_upwards [hShield, hEvW₁, hEvW₂] with n hSh hW1b hW2b
  by_contra hNotNn
  push Not at hNotNn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hW₁_pos : 0 < A₁ * (n : ℝ) + C₁ := lt_of_lt_of_le (by positivity) hW1b.1
  have hW₂_pos : 0 < A₂ * (n : ℝ) + C₂ := lt_of_lt_of_le (by positivity) hW2b.1
  obtain ⟨⟨m₁, hm₁⟩, ⟨m₂, hm₂⟩⟩ :=
    order10_neg_implies_simultaneous_inv_n_approx hR hW₁_pos hW₂_pos hNotNn
  rcases hSh with h1_far | h2_far
  · have hrat : (A₁ * (n : ℝ) + C₁) / (A₂ * (n : ℝ) + C₂) ≤ 4 * (A₁ / A₂) := by
      rw [div_le_iff₀ hW₂_pos]
      have : 4 * (A₁ / A₂) * (A₂ * (n : ℝ) + C₂) ≥ 4 * (A₁ / A₂) * ((1 / 2) * A₂ * (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hW2b.1 (by positivity)
      have hsimp : 4 * (A₁ / A₂) * ((1 / 2) * A₂ * (n : ℝ)) = 2 * A₁ * (n : ℝ) := by
        field_simp [hA₂.ne']; ring
      linarith [hW1b.2]
    have hrt : Real.sqrt (B₁ ^ 2 + B₂ ^ 2 * ((A₁ * (n : ℝ) + C₁) / (A₂ * (n : ℝ) + C₂))) ≤
        Real.sqrt (B₁ ^ 2 + 4 * B₂ ^ 2 * (A₁ / A₂)) :=
      Real.sqrt_le_sqrt (by nlinarith [sq_nonneg B₂])
    have hden : 2 * A₁ * (n : ℝ) ≤ 4 * (A₁ * (n : ℝ) + C₁) := by linarith [hW1b.1]
    have hbound :
        (|B₁| + Real.sqrt (B₁ ^ 2 + B₂ ^ 2 * ((A₁ * (n : ℝ) + C₁) / (A₂ * (n : ℝ) + C₂)))) /
          (4 * (A₁ * (n : ℝ) + C₁)) ≤
        (|B₁| + Real.sqrt (B₁ ^ 2 + 4 * B₂ ^ 2 * (A₁ / A₂))) / (2 * A₁ * (n : ℝ)) := by
      calc
        (|B₁| + Real.sqrt (B₁ ^ 2 + B₂ ^ 2 * ((A₁ * (n : ℝ) + C₁) / (A₂ * (n : ℝ) + C₂)))) /
            (4 * (A₁ * (n : ℝ) + C₁))
            ≤ (|B₁| + Real.sqrt (B₁ ^ 2 + 4 * B₂ ^ 2 * (A₁ / A₂))) / (4 * (A₁ * (n : ℝ) + C₁)) :=
              div_le_div_of_nonneg_right (by linarith) (by positivity)
        _ ≤ (|B₁| + Real.sqrt (B₁ ^ 2 + 4 * B₂ ^ 2 * (A₁ / A₂))) / (2 * A₁ * (n : ℝ)) := by
              by_cases hnum0 : |B₁| + Real.sqrt (B₁ ^ 2 + 4 * B₂ ^ 2 * (A₁ / A₂)) = 0
              · rw [hnum0, zero_div, zero_div]
              · have hnum_pos : 0 < |B₁| + Real.sqrt (B₁ ^ 2 + 4 * B₂ ^ 2 * (A₁ / A₂)) :=
                  lt_of_le_of_ne (by positivity) (Ne.symm hnum0)
                exact div_le_div_of_nonneg_left hnum_pos.le (by positivity) hden
    linarith [h1_far m₁]
  · have hrat : (A₂ * (n : ℝ) + C₂) / (A₁ * (n : ℝ) + C₁) ≤ 4 * (A₂ / A₁) := by
      rw [div_le_iff₀ hW₁_pos]
      have : 4 * (A₂ / A₁) * (A₁ * (n : ℝ) + C₁) ≥ 4 * (A₂ / A₁) * ((1 / 2) * A₁ * (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hW1b.1 (by positivity)
      have hsimp : 4 * (A₂ / A₁) * ((1 / 2) * A₁ * (n : ℝ)) = 2 * A₂ * (n : ℝ) := by
        field_simp [hA₁.ne']; ring
      linarith [hW2b.2]
    have hrt : Real.sqrt (B₂ ^ 2 + B₁ ^ 2 * ((A₂ * (n : ℝ) + C₂) / (A₁ * (n : ℝ) + C₁))) ≤
        Real.sqrt (B₂ ^ 2 + 4 * B₁ ^ 2 * (A₂ / A₁)) :=
      Real.sqrt_le_sqrt (by nlinarith [sq_nonneg B₁])
    have hden : 2 * A₂ * (n : ℝ) ≤ 4 * (A₂ * (n : ℝ) + C₂) := by linarith [hW2b.1]
    have hbound :
        (|B₂| + Real.sqrt (B₂ ^ 2 + B₁ ^ 2 * ((A₂ * (n : ℝ) + C₂) / (A₁ * (n : ℝ) + C₁)))) /
          (4 * (A₂ * (n : ℝ) + C₂)) ≤
        (|B₂| + Real.sqrt (B₂ ^ 2 + 4 * B₁ ^ 2 * (A₂ / A₁))) / (2 * A₂ * (n : ℝ)) := by
      calc
        (|B₂| + Real.sqrt (B₂ ^ 2 + B₁ ^ 2 * ((A₂ * (n : ℝ) + C₂) / (A₁ * (n : ℝ) + C₁)))) /
            (4 * (A₂ * (n : ℝ) + C₂))
            ≤ (|B₂| + Real.sqrt (B₂ ^ 2 + 4 * B₁ ^ 2 * (A₂ / A₁))) / (4 * (A₂ * (n : ℝ) + C₂)) :=
              div_le_div_of_nonneg_right (by linarith) (by positivity)
        _ ≤ (|B₂| + Real.sqrt (B₂ ^ 2 + 4 * B₁ ^ 2 * (A₂ / A₁))) / (2 * A₂ * (n : ℝ)) := by
              by_cases hnum0 : |B₂| + Real.sqrt (B₂ ^ 2 + 4 * B₁ ^ 2 * (A₂ / A₁)) = 0
              · rw [hnum0, zero_div, zero_div]
              · have hnum_pos : 0 < |B₂| + Real.sqrt (B₂ ^ 2 + 4 * B₁ ^ 2 * (A₂ / A₁)) :=
                  lt_of_le_of_ne (by positivity) (Ne.symm hnum0)
                exact div_le_div_of_nonneg_left hnum_pos.le (by positivity) hden
    linarith [h2_far m₂]

end

/-! ## 6. Compile-Time Transitive Foundational Dependency Check -/

section DependencyAudit

open Lean Elab Command

run_cmd do
  let targets : List Name := [
    ``Order8MultiFrequencyPositivity.exists_order8_recList_not_classesSatisfy_isTameClass,
    ``Order8MultiFrequencyPositivity.mixed_degree_not_eventually_nonneg_of_two_beta_not_mem_span,
    ``Order8MultiFrequencyPositivity.irrational_alpha1,
    ``Order8MultiFrequencyPositivity.two_mul_alpha2_not_mem_span_alpha1,
    ``Order8MultiFrequencyPositivity.order8_hypotenuse65_mixed_not_eventually_nonneg,
    ``Order8MultiFrequencyPositivity.order10_neg_implies_simultaneous_inv_n_approx,
    ``Order8MultiFrequencyPositivity.order10_eventually_nonneg_of_simultaneous_lower_bound
  ]
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for thm in targets do
    let deps ← collectAxioms thm
    for dep in deps do
      if dep ∉ allowed then
        throwError m!"Unexpected foundational dependency in {thm}: {dep}"

end DependencyAudit

end Order8MultiFrequencyPositivity

