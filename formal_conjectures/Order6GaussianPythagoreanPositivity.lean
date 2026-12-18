import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Lean.Elab.Command
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

/-!
# `FormalConjectures` Companion Module: Ultimate Positivity of the Order-6 Gaussian-Pythagorean Recurrence
(`Order6GaussianPythagoreanPositivity.lean`)

Self-contained Lean `v4.36.0` / Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` companion for our
[`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures) submission
(see `PR_SUBMISSION_GUIDE.md` for the drop-in `FormalConjectures.Util.ProblemImports` / `answer(sorry)` file):

1. **Open Decision Problem (`Order6UnitKickUltimatePositivity`):**
   Does the minimal-order-6 integer linear recurrence `order6UnitKickSeq` (`P(X) = (X - 25)^2 (X^2 + 14X + 625)^2`,
   `init = [0, 824, 57264, 280104, 22933344, 2428840984]`) satisfy `∀ᶠ n in Filter.atTop, 0 ≤ order6UnitKickSeq n`?
2. **Proved Equivalent Diophantine Formulation (`order6UnitKickUltimatePositivity_iff_coprimeExceedance_finite`):**
   Proves with zero `sorry` that `Order6UnitKickUltimatePositivity` holds if and only if
   `CoprimeExceedanceSet := {(p, q) : ℤ × ℕ | 1 ≤ q ∧ Int.gcd p q = 1 ∧ 0 < p - q * α < arctan(1 / (25 * q)) / π}`
   is finite, where `α = 1 / 4 + arctan(1 / 7) / π`.
3. **Fast CI-Safe Solved Sanity Checks (`order6UnitKickSeq_zero_and_prefix_pos` &
   `order6VariantASeq_sign_change_at_1345`):**
   Verifies `order6UnitKickSeq 0 = 0`, `0 < order6UnitKickSeq n` for `1 ≤ n ≤ 12` (the actual first negative
   index is the 69-digit convergent `q_149`, 6-kernel certified in `lean_skolem_bridge/Solution.lean`), and
   certifies that the `B_0 = 24` sibling recurrence `order6VariantASeq` stays positive at `n = 1344` and turns
   strictly negative at `n = 1345` (`q_5 = 1345`), refuting universal nonnegativity (`¬ ∀ n, 0 ≤ order6VariantASeq n`).
-/

namespace Order6SkolemPositivity

noncomputable section

open Real Set Filter

/-! ## 1. Explicit Order-6 Integer Linear Recurrence Definitions -/

/-- One shift-register step `u_{n+k} = ∑_{i=0}^{k-1} a_i * u_{n+i}`. -/
def recurrenceStep (a w : List ℤ) : List ℤ :=
  w.tail ++ [(List.zipWith (· * ·) a w).sum]

/-- The `n`-th term of the integer linear recurrence with coefficients `a` and initial window `init`. -/
def listRecurrence (a init : List ℤ) (n : ℕ) : ℤ :=
  ((recurrenceStep a)^[n] init).headD 0

/-- Coefficients `[a_0, ..., a_5]` of `P(X) = (X - 25)^2 (X^2 + 14X + 625)^2`. -/
def order6Coeffs : List ℤ :=
  [-244140625, 8593750, -419375, 37300, -671, 22]

/-- Initial values `[u_0, ..., u_5]` of the unit-kick (`B_0 = 1`) Order-6 sequence (`Variant B`). -/
def order6UnitKickInit : List ℤ :=
  [0, 824, 57264, 280104, 22933344, 2428840984]

/-- Initial values `[u_0, ..., u_5]` of the `B_0 = 24` sibling Order-6 sequence (`Variant A`). -/
def order6VariantAInit : List ℤ :=
  [0, 1376, 49536, 43296, 31078656, 2462811616]

/-- The Order-6 Gaussian-Pythagorean unit-kick integer linear recurrence (`Variant B`). -/
def order6UnitKickSeq (n : ℕ) : ℤ :=
  listRecurrence order6Coeffs order6UnitKickInit n

/-- The Order-6 Gaussian-Pythagorean `B_0 = 24` sibling integer linear recurrence (`Variant A`). -/
def order6VariantASeq (n : ℕ) : ℤ :=
  listRecurrence order6Coeffs order6VariantAInit n

/-- **Open Research Question (`AMS 11`):**
Is `order6UnitKickSeq n ≥ 0` for all sufficiently large `n : ℕ`? -/
def Order6UnitKickUltimatePositivity : Prop :=
  ∀ᶠ n in Filter.atTop, 0 ≤ order6UnitKickSeq n

/-- Normalized rotation angle `α = arg((-7 + 24i) / 25) / (2π) = 1 / 4 + arctan(1 / 7) / π`. -/
def alphaRot : ℝ :=
  1 / 4 + Real.arctan (1 / 7) / Real.pi

/-- Set of primitive (`gcd(p, q) = 1`) upper rational approximations to `alphaRot` exceeding the exact
half-angle `arctan` threshold `0 < p - q * alphaRot < arctan(1 / (25 * q)) / π`. -/
def CoprimeExceedanceSet : Set (ℤ × ℕ) :=
  {pq | 1 ≤ pq.2 ∧ Int.gcd pq.1 pq.2 = 1 ∧
    0 < (pq.1 : ℝ) - (pq.2 : ℝ) * alphaRot ∧
    (pq.1 : ℝ) - (pq.2 : ℝ) * alphaRot < Real.arctan (1 / (25 * (pq.2 : ℝ))) / Real.pi}

/-! ## 2. Closed-Form Equivalence & Fast Solved Sanity Checks -/

def gPow : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | n + 1 =>
    let p := gPow n
    (-7 * p.1 - 24 * p.2, 24 * p.1 - 7 * p.2)

def unitKickClosedForm (n : ℕ) : ℤ :=
  25 * (n : ℤ) * ((25 : ℤ) ^ n - (gPow n).1) + (gPow n).2

def variantAClosedForm (n : ℕ) : ℤ :=
  25 * (n : ℤ) * ((25 : ℤ) ^ n - (gPow n).1) + 24 * (gPow n).2

private def stateWin (f : ℕ → ℤ) (n : ℕ) : List ℤ :=
  [f n, f (n + 1), f (n + 2), f (n + 3), f (n + 4), f (n + 5)]

private lemma closedForm_step6 (B₀ : ℤ) (n : ℕ) :
    let f := fun k : ℕ => 25 * (k : ℤ) * ((25 : ℤ) ^ k - (gPow k).1) + B₀ * (gPow k).2
    f (n + 6) =
      -244140625 * f n + 8593750 * f (n + 1) - 419375 * f (n + 2) +
      37300 * f (n + 3) - 671 * f (n + 4) + 22 * f (n + 5) := by
  intro f
  dsimp only [f]
  simp only [gPow, pow_succ, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
  ring

private lemma iterate_closedForm (B₀ : ℤ) (init : List ℤ)
    (h0 : init = stateWin (fun k => 25 * (k : ℤ) * ((25 : ℤ) ^ k - (gPow k).1) + B₀ * (gPow k).2) 0)
    (n : ℕ) :
    listRecurrence order6Coeffs init n =
      25 * (n : ℤ) * ((25 : ℤ) ^ n - (gPow n).1) + B₀ * (gPow n).2 := by
  let f := fun k : ℕ => 25 * (k : ℤ) * ((25 : ℤ) ^ k - (gPow k).1) + B₀ * (gPow k).2
  have hStep : ∀ m : ℕ, recurrenceStep order6Coeffs (stateWin f m) = stateWin f (m + 1) := by
    intro m
    simp only [recurrenceStep, order6Coeffs, stateWin, List.tail_cons, List.zipWith_cons_cons,
      List.zipWith_nil_right, List.sum_cons, List.sum_nil, List.cons_append, List.nil_append]
    have h6 : f (m + 6) =
        -244140625 * f m + 8593750 * f (m + 1) - 419375 * f (m + 2) +
        37300 * f (m + 3) - 671 * f (m + 4) + 22 * f (m + 5) := closedForm_step6 B₀ m
    have h1 : m + 1 + 1 = m + 2 := by omega
    have h2 : m + 1 + 2 = m + 3 := by omega
    have h3 : m + 1 + 3 = m + 4 := by omega
    have h4 : m + 1 + 4 = m + 5 := by omega
    have h5 : m + 1 + 5 = m + 6 := by omega
    rw [h1, h2, h3, h4, h5]
    congr 1; congr 1; congr 1; congr 1; congr 1; congr 1
    linarith
  have hGen : ∀ k m : ℕ, (recurrenceStep order6Coeffs)^[k] (stateWin f m) = stateWin f (m + k) := by
    intro k
    induction k with
    | zero => intro m; simp
    | succ k ih =>
        intro m
        rw [Function.iterate_succ_apply, hStep m, ih (m + 1)]
        congr 1; omega
  unfold listRecurrence
  rw [h0, hGen n 0, Nat.zero_add]
  rfl

theorem order6UnitKickSeq_eq_closedForm (n : ℕ) :
    order6UnitKickSeq n = unitKickClosedForm n := by
  unfold order6UnitKickSeq unitKickClosedForm
  have h := iterate_closedForm 1 order6UnitKickInit (by decide) n
  simpa using h

theorem order6VariantASeq_eq_closedForm (n : ℕ) :
    order6VariantASeq n = variantAClosedForm n := by
  unfold order6VariantASeq variantAClosedForm
  exact iterate_closedForm 24 order6VariantAInit (by decide) n

/-- **Sanity Check 1 (`Variant B` Initial Prefix):**
`order6UnitKickSeq 0 = 0` and `0 < order6UnitKickSeq n` across `1 ≤ n ≤ 12` (two full 6-register
turnovers; in fact `0 < order6UnitKickSeq n` for all `1 ≤ n < q_149 ≈ 9.277 × 10^68`). -/
theorem order6UnitKickSeq_zero_and_prefix_pos :
    order6UnitKickSeq 0 = 0 ∧
    ∀ n : ℕ, 1 ≤ n → n ≤ 12 → 0 < order6UnitKickSeq n := by
  refine ⟨by decide, ?_⟩
  intro n hn1 hn12
  rw [order6UnitKickSeq_eq_closedForm]
  match n with
  | 1 => decide | 2 => decide | 3 => decide | 4 => decide
  | 5 => decide | 6 => decide | 7 => decide | 8 => decide
  | 9 => decide | 10 => decide | 11 => decide | 12 => decide
  | 0 => omega | k + 13 => omega

private def gMul (p q : ℤ × ℤ) : ℤ × ℤ :=
  (p.1 * q.1 - p.2 * q.2, p.1 * q.2 + p.2 * q.1)

private lemma gPow_add (a : ℕ) : ∀ b : ℕ, gPow (a + b) = gMul (gPow a) (gPow b)
  | 0 => by ext <;> simp [gPow, gMul]
  | b + 1 => by
      rw [← Nat.add_assoc, gPow, gPow_add a b, gPow]
      ext <;> dsimp [gMul] <;> ring

private def bitsToNat (acc : ℕ) : List Bool → ℕ
  | [] => acc
  | false :: bs => bitsToNat (2 * acc) bs
  | true :: bs => bitsToNat (2 * acc + 1) bs

private def bitsToGPow (acc : ℤ × ℤ) : List Bool → ℤ × ℤ
  | [] => acc
  | false :: bs => bitsToGPow (gMul acc acc) bs
  | true :: bs => bitsToGPow (gMul (gMul acc acc) (-7, 24)) bs

private def bitsToPow25 (acc : ℤ) : List Bool → ℤ
  | [] => acc
  | false :: bs => bitsToPow25 (acc * acc) bs
  | true :: bs => bitsToPow25 (acc * acc * 25) bs

private lemma bitsToGPow_eq : ∀ (bs : List Bool) (acc : ℕ),
    bitsToGPow (gPow acc) bs = gPow (bitsToNat acc bs)
  | [], _ => rfl
  | false :: bs, acc => by
      dsimp only [bitsToGPow, bitsToNat]
      have h1 : gMul (gPow acc) (gPow acc) = gPow (2 * acc) := by
        rw [Nat.two_mul, gPow_add]
      rw [h1]
      exact bitsToGPow_eq bs (2 * acc)
  | true :: bs, acc => by
      dsimp only [bitsToGPow, bitsToNat]
      have h1 : gMul (gMul (gPow acc) (gPow acc)) (-7, 24) = gPow (2 * acc + 1) := by
        have hstep : gPow ((acc + acc) + 1) = gMul (gMul (gPow acc) (gPow acc)) (-7, 24) := by
          rw [gPow_add (acc + acc) 1, gPow_add acc acc]; rfl
        rw [Nat.two_mul, hstep]
      rw [h1]
      exact bitsToGPow_eq bs (2 * acc + 1)

private lemma bitsToPow25_eq : ∀ (bs : List Bool) (acc : ℕ),
    bitsToPow25 ((25 : ℤ) ^ acc) bs = (25 : ℤ) ^ (bitsToNat acc bs)
  | [], _ => rfl
  | false :: bs, acc => by
      dsimp only [bitsToPow25, bitsToNat]
      have h1 : (25 : ℤ) ^ acc * (25 : ℤ) ^ acc = (25 : ℤ) ^ (2 * acc) := by
        rw [Nat.two_mul, pow_add]
      rw [h1]
      exact bitsToPow25_eq bs (2 * acc)
  | true :: bs, acc => by
      dsimp only [bitsToPow25, bitsToNat]
      have h1 : (25 : ℤ) ^ acc * (25 : ℤ) ^ acc * 25 = (25 : ℤ) ^ (2 * acc + 1) := by
        rw [Nat.two_mul, pow_succ, pow_add]
      rw [h1]
      exact bitsToPow25_eq bs (2 * acc + 1)

/-- **Sanity Check 2 (`Variant A` Sign Flip at `q_5 = 1345`):**
`order6VariantASeq 8 = 52969170756096`, `0 < order6VariantASeq 1344`, and
`order6VariantASeq 1345 < 0`, refuting universal nonnegativity (`¬ ∀ n : ℕ, 0 ≤ order6VariantASeq n`). -/
theorem order6VariantASeq_sign_change_at_1345 :
    order6VariantASeq 8 = 52969170756096 ∧
    0 < order6VariantASeq 1344 ∧
    order6VariantASeq 1345 < 0 ∧
    ¬ (∀ n : ℕ, 0 ≤ order6VariantASeq n) := by
  have h8 : order6VariantASeq 8 = 52969170756096 := by
    rw [order6VariantASeq_eq_closedForm]; decide
  let bs1344 : List Bool := [true, false, true, false, true, false, false, false, false, false, false]
  let bs1345 : List Bool := [true, false, true, false, true, false, false, false, false, false, true]
  have hn1344 : bitsToNat 0 bs1344 = 1344 := by decide
  have hn1345 : bitsToNat 0 bs1345 = 1345 := by decide
  have hg1344 : gPow 1344 = bitsToGPow (1, 0) bs1344 := by
    rw [← hn1344, ← bitsToGPow_eq bs1344 0]; rfl
  have hg1345 : gPow 1345 = bitsToGPow (1, 0) bs1345 := by
    rw [← hn1345, ← bitsToGPow_eq bs1345 0]; rfl
  have hp1344 : (25 : ℤ) ^ 1344 = bitsToPow25 1 bs1344 := by
    rw [← hn1344, ← bitsToPow25_eq bs1344 0]; rfl
  have hp1345 : (25 : ℤ) ^ 1345 = bitsToPow25 1 bs1345 := by
    rw [← hn1345, ← bitsToPow25_eq bs1345 0]; rfl
  have h1344 : 0 < order6VariantASeq 1344 := by
    rw [order6VariantASeq_eq_closedForm]
    unfold variantAClosedForm
    rw [hg1344, hp1344]
    decide
  have h1345 : order6VariantASeq 1345 < 0 := by
    rw [order6VariantASeq_eq_closedForm]
    unfold variantAClosedForm
    rw [hg1345, hp1345]
    decide
  refine ⟨h8, h1344, h1345, ?_⟩
  intro hAll
  exact absurd (hAll 1345) (not_le.mpr h1345)

/-! ## 3. Self-Contained Equivalence Proof: `Order6UnitKickUltimatePositivity ↔ CoprimeExceedanceSet.Finite` -/

private lemma alphaRot_bounds : 1 / 4 < alphaRot ∧ alphaRot < 1 / 2 := by
  unfold alphaRot
  have hpi : 0 < Real.pi := Real.pi_pos
  have hatan_pos : 0 < Real.arctan (1 / 7 : ℝ) := Real.arctan_pos.mpr (by norm_num)
  have hatan_lt : Real.arctan (1 / 7 : ℝ) < Real.pi / 4 := by
    rw [← Real.arctan_one]
    exact Real.arctan_lt_arctan_iff.mpr (by norm_num)
  constructor
  · have : 0 < Real.arctan (1 / 7 : ℝ) / Real.pi := div_pos hatan_pos hpi
    linarith
  · have hdiv : Real.arctan (1 / 7 : ℝ) / Real.pi < (Real.pi / 4) / Real.pi :=
      div_lt_div_of_pos_right hatan_lt hpi
    have hsimp : (Real.pi / 4) / Real.pi = 1 / 4 := by field_simp [hpi.ne']
    linarith

private lemma cos_sin_two_pi_alphaRot :
    Real.cos (2 * Real.pi * alphaRot) = -7 / 25 ∧
    Real.sin (2 * Real.pi * alphaRot) = 24 / 25 := by
  set φ : ℝ := Real.arctan (1 / 7 : ℝ)
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hAngle : 2 * Real.pi * alphaRot = Real.pi / 2 + 2 * φ := by
    unfold alphaRot; field_simp [hpi]; ring
  have hcos_pos : 0 < Real.cos φ := Real.cos_arctan_pos (1 / 7 : ℝ)
  have hcos_sq : Real.cos φ ^ 2 = 49 / 50 := by rw [Real.cos_sq_arctan]; norm_num
  have hsin_eq : Real.sin φ = (1 / 7 : ℝ) * Real.cos φ := by
    have htan : Real.tan φ = 1 / 7 := Real.tan_arctan (1 / 7 : ℝ)
    rw [Real.tan_eq_sin_div_cos] at htan
    exact (div_eq_iff hcos_pos.ne').mp htan
  have hcos2 : Real.cos (2 * φ) = 24 / 25 := by rw [Real.cos_two_mul, hcos_sq]; norm_num
  have hsin2 : Real.sin (2 * φ) = 7 / 25 := by
    rw [Real.sin_two_mul, hsin_eq]
    have : 2 * (1 / 7 * Real.cos φ) * Real.cos φ = (2 / 7 : ℝ) * Real.cos φ ^ 2 := by ring
    rw [this, hcos_sq]; norm_num
  rw [hAngle, Real.cos_add, Real.sin_add, Real.cos_pi_div_two, Real.sin_pi_div_two, hcos2, hsin2]
  norm_num

private lemma gPow_eq_trig (n : ℕ) :
    ((gPow n).1 : ℝ) = (25 : ℝ) ^ n * Real.cos (2 * Real.pi * (n : ℝ) * alphaRot) ∧
    ((gPow n).2 : ℝ) = (25 : ℝ) ^ n * Real.sin (2 * Real.pi * (n : ℝ) * alphaRot) := by
  induction n with
  | zero => simp [gPow]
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

private lemma order6UnitKickSeq_neg_iff {n : ℕ} (hn : 1 ≤ n) :
    order6UnitKickSeq n < 0 ↔
      ∃ m : ℤ,
        0 < (m : ℝ) - (n : ℝ) * alphaRot ∧
        (m : ℝ) - (n : ℝ) * alphaRot < Real.arctan (1 / (25 * (n : ℝ))) / Real.pi := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have h25n_pos : (0 : ℝ) < 25 * (n : ℝ) := by
    have : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  have hpow_pos : (0 : ℝ) < (25 : ℝ) ^ n := by positivity
  have htrig : ((order6UnitKickSeq n : ℤ) : ℝ) =
      (25 : ℝ) ^ n *
        (25 * (n : ℝ) * (1 - Real.cos (2 * Real.pi * (n : ℝ) * alphaRot)) +
          Real.sin (2 * Real.pi * (n : ℝ) * alphaRot)) := by
    rw [order6UnitKickSeq_eq_closedForm]
    unfold unitKickClosedForm
    obtain ⟨hRe, hIm⟩ := gPow_eq_trig n
    push_cast; rw [hRe, hIm]; ring
  have hHalf : ∀ m : ℤ,
      let ψ : ℝ := Real.pi * ((m : ℝ) - (n : ℝ) * alphaRot)
      25 * (n : ℝ) * (1 - Real.cos (2 * Real.pi * (n : ℝ) * alphaRot)) +
          Real.sin (2 * Real.pi * (n : ℝ) * alphaRot) =
        2 * Real.sin ψ * (25 * (n : ℝ) * Real.sin ψ - Real.cos ψ) := by
    intro m ψ
    have hAng : 2 * Real.pi * (n : ℝ) * alphaRot = -(2 * ψ) + (m : ℝ) * (2 * Real.pi) := by
      dsimp [ψ]; ring
    rw [hAng, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi,
      Real.cos_neg, Real.sin_neg, Real.cos_two_mul', Real.sin_two_mul]
    have hsq := Real.cos_sq_add_sin_sq ψ
    linear_combination (-25 * (n : ℝ)) * hsq
  rw [← Int.cast_lt_zero (R := ℝ), htrig]
  constructor
  · intro hNeg
    have hInner :
        25 * (n : ℝ) * (1 - Real.cos (2 * Real.pi * (n : ℝ) * alphaRot)) +
          Real.sin (2 * Real.pi * (n : ℝ) * alphaRot) < 0 := by
      by_contra hGe
      push Not at hGe
      have : 0 ≤ (25 : ℝ) ^ n *
          (25 * (n : ℝ) * (1 - Real.cos (2 * Real.pi * (n : ℝ) * alphaRot)) +
            Real.sin (2 * Real.pi * (n : ℝ) * alphaRot)) := mul_nonneg hpow_pos.le hGe
      linarith
    let m : ℤ := ⌊(n : ℝ) * alphaRot⌋ + 1
    have hm_gt : 0 < (m : ℝ) - (n : ℝ) * alphaRot := by
      have hlt : (n : ℝ) * alphaRot < (m : ℝ) := by
        dsimp [m]; push_cast; exact Int.lt_floor_add_one _
      linarith
    have hm_le : (m : ℝ) - (n : ℝ) * alphaRot ≤ 1 := by
      have hle : ((⌊(n : ℝ) * alphaRot⌋ : ℤ) : ℝ) ≤ (n : ℝ) * alphaRot := Int.floor_le _
      dsimp [m]; push_cast; linarith
    refine ⟨m, hm_gt, ?_⟩
    set ψ : ℝ := Real.pi * ((m : ℝ) - (n : ℝ) * alphaRot)
    have hFac := hHalf m
    change 25 * (n : ℝ) * (1 - Real.cos (2 * Real.pi * (n : ℝ) * alphaRot)) +
        Real.sin (2 * Real.pi * (n : ℝ) * alphaRot) =
      2 * Real.sin ψ * (25 * (n : ℝ) * Real.sin ψ - Real.cos ψ) at hFac
    rw [hFac] at hInner
    have hψ_pos : 0 < ψ := mul_pos hpi hm_gt
    have hψ_le_pi : ψ ≤ Real.pi := by
      calc ψ = Real.pi * ((m : ℝ) - (n : ℝ) * alphaRot) := rfl
        _ ≤ Real.pi * 1 := mul_le_mul_of_nonneg_left hm_le hpi.le
        _ = Real.pi := mul_one _
    have hψ_lt_pi : ψ < Real.pi := by
      rcases lt_or_eq_of_le hψ_le_pi with hlt | heq
      · exact hlt
      · exfalso; rw [heq, Real.sin_pi] at hInner; norm_num at hInner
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
      have := Real.cos_nonpos_of_pi_div_two_le_of_le hGe (by linarith)
      linarith
    have htan_lt : Real.tan ψ < 1 / (25 * (n : ℝ)) := by
      rw [Real.tan_eq_sin_div_cos, div_lt_div_iff₀ hcos_pos h25n_pos]
      linarith
    have hψ_lt_atan : ψ < Real.arctan (1 / (25 * (n : ℝ))) := by
      rw [← Real.arctan_tan (by linarith) hψ_lt_half]
      exact Real.arctan_lt_arctan_iff.mpr htan_lt
    rw [lt_div_iff₀ hpi]
    simpa [ψ, mul_comm] using hψ_lt_atan
  · rintro ⟨m, hm_pos, hm_lt⟩
    set ψ : ℝ := Real.pi * ((m : ℝ) - (n : ℝ) * alphaRot)
    have hFac := hHalf m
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
    have hsin_pos : 0 < Real.sin ψ := Real.sin_pos_of_pos_of_lt_pi hψ_pos (by linarith)
    have hcos_pos : 0 < Real.cos ψ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hψ_lt_half⟩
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

/-- **Proved Two-Way Reduction (`Order6UnitKickUltimatePositivity ↔ CoprimeExceedanceSet.Finite`):**
Equates the open `UltimatePositivity` question on `order6UnitKickSeq` to finiteness of primitive
upper rational approximations exceeding the exact `arctan` threshold. -/
theorem order6UnitKickUltimatePositivity_iff_coprimeExceedance_finite :
    Order6UnitKickUltimatePositivity ↔ CoprimeExceedanceSet.Finite := by
  unfold Order6UnitKickUltimatePositivity
  obtain ⟨hα_gt, hα_lt⟩ := alphaRot_bounds
  have hpi : 0 < Real.pi := Real.pi_pos
  constructor
  · intro hEv
    rw [Filter.eventually_atTop] at hEv
    rcases hEv with ⟨N, hN⟩
    let box : Finset (ℤ × ℕ) := Finset.Icc (0 : ℤ) (N : ℤ) ×ˢ Finset.range N
    refine box.finite_toSet.subset ?_
    rintro ⟨p, q⟩ ⟨hq1, _hgcd, hpos, hlt⟩
    dsimp only at hq1 hpos hlt
    have hq_neg : order6UnitKickSeq q < 0 :=
      (order6UnitKickSeq_neg_iff hq1).mpr ⟨p, hpos, hlt⟩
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
      push_cast; linarith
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
    have hNegSub : {n : ℕ | order6UnitKickSeq n < 0} ⊆
        ⋃ pq ∈ CoprimeExceedanceSet, fiber pq := by
      intro n hn_neg
      change order6UnitKickSeq n < 0 at hn_neg
      have hn1 : 1 ≤ n := by
        rcases Nat.eq_zero_or_pos n with rfl | hpos
        · exfalso
          have h0 : order6UnitKickSeq 0 = 0 := by decide
          omega
        · omega
      obtain ⟨m, hm_pos, hm_lt⟩ := (order6UnitKickSeq_neg_iff hn1).mp hn_neg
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
      have hgcd : Int.gcd p q = 1 := Nat.coprime_div_gcd_div_gcd hd_pos
      have hdp : (d : ℤ) * p = m := by
        dsimp [p]; rw [← hm_eq]; exact_mod_cast hdm
      have hFactor : (m : ℝ) - (n : ℝ) * alphaRot = (d : ℝ) * ((p : ℝ) - (q : ℝ) * alphaRot) := by
        rw [← hdp, ← hdn]; push_cast; ring
      have hd_pos_real : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
      have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
      have hbase_pos : 0 < (p : ℝ) - (q : ℝ) * alphaRot := by
        rw [hFactor] at hm_pos
        exact pos_of_mul_pos_right hm_pos hd_pos_real.le
      have hbase_lt : (p : ℝ) - (q : ℝ) * alphaRot < Real.arctan (1 / (25 * (q : ℝ))) / Real.pi := by
        have harg_le : 1 / (25 * (n : ℝ)) ≤ 1 / (25 * (q : ℝ)) := by
          rw [← hdn]; push_cast
          have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
          apply one_div_le_one_div_of_le (by positivity)
          nlinarith
        have hatan_le : Real.arctan (1 / (25 * (n : ℝ))) / Real.pi ≤
            Real.arctan (1 / (25 * (q : ℝ))) / Real.pi :=
          div_le_div_of_nonneg_right (Real.arctan_mono harg_le) hpi.le
        have hle_mul : (p : ℝ) - (q : ℝ) * alphaRot ≤ (m : ℝ) - (n : ℝ) * alphaRot := by
          rw [hFactor]; nlinarith
        exact lt_of_le_of_lt hle_mul (lt_of_lt_of_le hm_lt hatan_le)
      have hMemC : (p, q) ∈ CoprimeExceedanceSet := ⟨hq1, hgcd, hbase_pos, hbase_lt⟩
      have hmul_lt_one : (d : ℝ) * ((p : ℝ) - (q : ℝ) * alphaRot) < 1 := by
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
    have hNegFin : {n : ℕ | order6UnitKickSeq n < 0}.Finite :=
      hUnionFin.subset hNegSub
    obtain ⟨B, hB⟩ := hNegFin.bddAbove
    rw [Filter.eventually_atTop]
    refine ⟨B + 1, fun n hn => ?_⟩
    by_contra hNot
    push Not at hNot
    have hn_le_B : n ≤ B := hB hNot
    omega

end

/-! ## 4. Compile-Time Transitive Foundational Dependency Check -/

section DependencyAudit

open Lean Elab Command

run_cmd do
  let targets : List Name := [
    ``Order6SkolemPositivity.order6UnitKickSeq_eq_closedForm,
    ``Order6SkolemPositivity.order6VariantASeq_eq_closedForm,
    ``Order6SkolemPositivity.order6UnitKickSeq_zero_and_prefix_pos,
    ``Order6SkolemPositivity.order6VariantASeq_sign_change_at_1345,
    ``Order6SkolemPositivity.order6UnitKickUltimatePositivity_iff_coprimeExceedance_finite
  ]
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for thm in targets do
    let deps ← collectAxioms thm
    for dep in deps do
      if dep ∉ allowed then
        throwError m!"Unexpected foundational dependency in {thm}: {dep}"

#print axioms Order6SkolemPositivity.order6UnitKickSeq_zero_and_prefix_pos
#print axioms Order6SkolemPositivity.order6VariantASeq_sign_change_at_1345
#print axioms Order6SkolemPositivity.order6UnitKickUltimatePositivity_iff_coprimeExceedance_finite

end DependencyAudit

end Order6SkolemPositivity
