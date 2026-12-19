import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Command
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Li–Cayley Positivity & `UltimatePositivity` Bridge to Cross-Lab Dirichlet GRH
(`LiCayleyGrhPositivityBridge.lean`)

Formalized in Lean 4 against stock `Mathlib` (`v4.36.0`) with zero `sorry`, zero `native_decide`,
and standard foundational axioms `{propext, Classical.choice, Quot.sound}`.

This module bridges our linear recurrence / exponential-sum **`UltimatePositivity`** program
(`Order6ExactThresholdEquivalence.lean`, `Order6CriticalThresholdPi.lean`) directly to the
five-way cross-lab Dirichlet Generalized Riemann Hypothesis hub (`CrossLabGRHBridge.lean`,
specifically `CompletedLFunctionGRH`):

1. **Li–Cayley Conformal Trichotomy & Strip-Reflection Reciprocity
   (`norm_liCayley_eq_one_iff`, `one_lt_norm_liCayley_iff`, `liCayley_stripReflect`):**
   Under `liCayley ρ := 1 - 1 / ρ` and `stripReflect ρ := 1 - starRingEnd ℂ ρ`:
   - For `ρ ≠ 0`, `‖liCayley ρ‖ = 1 ↔ ρ.re = 1 / 2`, `‖liCayley ρ‖ < 1 ↔ 1 / 2 < ρ.re`, and
     `1 < ‖liCayley ρ‖ ↔ ρ.re < 1 / 2`.
   - For `ρ ≠ 0` and `ρ ≠ 1`, `liCayley (stripReflect ρ) = (starRingEnd ℂ (liCayley ρ))⁻¹`, so
     `‖liCayley (stripReflect ρ)‖ = ‖liCayley ρ‖⁻¹`.
2. **Angle-Free Simultaneous Torus Pigeonhole & Finite-Multiset `UltimatePositivity` Equivalence
   (`exists_mul_pow_re_ge_five_ninths`, `multiset_liPositivity_iff_all_re_eq_half`):**
   For any finite multiset `Z : Multiset ℂ` in the open critical strip `0 < ρ.re < 1` closed under
   `stripReflect` (`∀ ρ ∈ Z, 1 - starRingEnd ℂ ρ ∈ Z`), let
   `liSeq Z n := (Z.map (fun ρ => 1 - ((liCayley ρ) ^ n).re)).sum`.
   Using a trigonometry-free `3 × 3` box pigeonhole alignment on `[-1, 1]²`, we prove the
   three-way equivalence:
   `(∀ ρ ∈ Z, ρ.re = 1 / 2) ↔ (∀ n : ℕ, 0 ≤ liSeq Z n) ↔ (∀ᶠ n in Filter.atTop, 0 ≤ liSeq Z n)`.
3. **Schwarz Conjugation Symmetry for Complex Dirichlet `L`-Functions & Four-Way `GRH` Equivalence
   (`LFunction_inv_conj`, `primitive_completedLFunction_zero_strip_and_involution`,
   `completedLFunctionGRH_iff_multiset_ultimatePositivity`):**
   Proves `χ⁻¹.LFunction (starRingEnd ℂ s) = starRingEnd ℂ (χ.LFunction s)` for all `s ≠ 1` across
   arbitrary (including non-real, non-self-dual) Dirichlet characters `χ`, deduces that the
   non-pole zeros of any primitive `χ.completedLFunction` lie strictly inside `0 < ρ.re < 1` and
   are closed under `ρ ↦ 1 - starRingEnd ℂ ρ` (so `{ρ, stripReflect ρ}` is always a non-vacuous
   symmetric zero multiset), and establishes the exact equivalence between
   `CompletedLFunctionGRH` (matching `CrossLabGRHBridge.CompletedLFunctionGRH` verbatim) and
   `UltimatePositivity` of `liSeq Z` across all finite symmetric zero multisets `Z`.
-/

namespace LiCayleyGrhPositivityBridge

open Complex Filter
open scoped Topology BigOperators

/-! ## 1. Li–Cayley Conformal Map and Critical-Strip Reflection Algebra -/

/-- The Li–Cayley map `w(ρ) = 1 - 1 / ρ`, sending the critical line `ρ.re = 1 / 2` onto the unit
circle `‖w‖ = 1`, the open right half-plane `1 / 2 < ρ.re` inside the open unit disk `‖w‖ < 1`,
and the open left half-plane `ρ.re < 1 / 2` outside the closed unit disk `1 < ‖w‖`. -/
noncomputable def liCayley (ρ : ℂ) : ℂ :=
  1 - 1 / ρ

/-- The composed functional-equation + Schwarz-reflection involution `τ(ρ) = 1 - conj(ρ)` fixing
every point on the critical line `ρ.re = 1 / 2` while preserving the imaginary ordinate `ρ.im`. -/
noncomputable def stripReflect (ρ : ℂ) : ℂ :=
  1 - starRingEnd ℂ ρ

@[simp]
theorem stripReflect_involutive (ρ : ℂ) : stripReflect (stripReflect ρ) = ρ := by
  unfold stripReflect
  rw [map_sub, map_one, RingHomCompTriple.comp_apply, RingHom.id_apply]
  ring

@[simp]
theorem stripReflect_re (ρ : ℂ) : (stripReflect ρ).re = 1 - ρ.re := by
  simp [stripReflect]

@[simp]
theorem stripReflect_im (ρ : ℂ) : (stripReflect ρ).im = ρ.im := by
  simp [stripReflect]

theorem stripReflect_eq_self_iff (ρ : ℂ) : stripReflect ρ = ρ ↔ ρ.re = 1 / 2 := by
  rw [Complex.ext_iff, stripReflect_re, stripReflect_im]
  constructor
  · rintro ⟨hre, _⟩
    linarith
  · intro hre
    exact ⟨by linarith, rfl⟩

theorem stripReflect_in_strip {ρ : ℂ} (h0 : 0 < ρ.re) (h1 : ρ.re < 1) :
    0 < (stripReflect ρ).re ∧ (stripReflect ρ).re < 1 := by
  rw [stripReflect_re]
  exact ⟨by linarith, by linarith⟩

theorem liCayley_eq_sub_div {ρ : ℂ} (hρ : ρ ≠ 0) : liCayley ρ = (ρ - 1) / ρ := by
  unfold liCayley
  field_simp [hρ]

private theorem norm_sub_one_sq_sub_norm_sq (ρ : ℂ) :
    ‖ρ - 1‖ ^ 2 - ‖ρ‖ ^ 2 = 1 - 2 * ρ.re := by
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp only [sub_re, one_re, sub_im, one_im, sub_zero]
  ring

/-- For `ρ ≠ 0`, `‖liCayley ρ‖ = 1` holds if and only if `ρ` lies on the critical line
`ρ.re = 1 / 2`. -/
theorem norm_liCayley_eq_one_iff {ρ : ℂ} (hρ : ρ ≠ 0) :
    ‖liCayley ρ‖ = 1 ↔ ρ.re = 1 / 2 := by
  have hnorm_pos : 0 < ‖ρ‖ := norm_pos_iff.mpr hρ
  rw [liCayley_eq_sub_div hρ, norm_div, div_eq_one_iff_eq hnorm_pos.ne',
    ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
  have hdiff := norm_sub_one_sq_sub_norm_sq ρ
  constructor <;> intro h <;> linarith

/-- For `ρ ≠ 0`, `‖liCayley ρ‖ < 1` holds if and only if `1 / 2 < ρ.re`. -/
theorem norm_liCayley_lt_one_iff {ρ : ℂ} (hρ : ρ ≠ 0) :
    ‖liCayley ρ‖ < 1 ↔ 1 / 2 < ρ.re := by
  have hnorm_pos : 0 < ‖ρ‖ := norm_pos_iff.mpr hρ
  rw [liCayley_eq_sub_div hρ, norm_div, div_lt_one hnorm_pos,
    ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)]
  have hdiff := norm_sub_one_sq_sub_norm_sq ρ
  constructor <;> intro h <;> linarith

/-- For `ρ ≠ 0`, `1 < ‖liCayley ρ‖` holds if and only if `ρ.re < 1 / 2`. -/
theorem one_lt_norm_liCayley_iff {ρ : ℂ} (hρ : ρ ≠ 0) :
    1 < ‖liCayley ρ‖ ↔ ρ.re < 1 / 2 := by
  have hnorm_pos : 0 < ‖ρ‖ := norm_pos_iff.mpr hρ
  rw [liCayley_eq_sub_div hρ, norm_div, one_lt_div hnorm_pos,
    ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)]
  have hdiff := norm_sub_one_sq_sub_norm_sq ρ
  constructor <;> intro h <;> linarith

/-- Exact algebraic reciprocity of `liCayley` under `stripReflect`:
`liCayley (1 - conj ρ) = (conj (liCayley ρ))⁻¹` for `ρ ∉ {0, 1}`. -/
theorem liCayley_stripReflect {ρ : ℂ} (hρ0 : ρ ≠ 0) (hρ1 : ρ ≠ 1) :
    liCayley (stripReflect ρ) = (starRingEnd ℂ (liCayley ρ))⁻¹ := by
  have hc0 : starRingEnd ℂ ρ ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr hρ0
  have hsr0 : stripReflect ρ ≠ 0 := by
    unfold stripReflect
    intro h
    have hc1 : starRingEnd ℂ ρ = 1 := (sub_eq_zero.mp h).symm
    apply hρ1
    simpa using congrArg (starRingEnd ℂ) hc1
  have hc_sub : starRingEnd ℂ ρ - 1 ≠ 0 := by
    intro h
    have hc1 : starRingEnd ℂ ρ = 1 := sub_eq_zero.mp h
    apply hρ1
    simpa using congrArg (starRingEnd ℂ) hc1
  rw [liCayley_eq_sub_div hsr0, liCayley_eq_sub_div hρ0]
  unfold stripReflect
  rw [map_div₀, map_sub, map_one, inv_div]
  field_simp [hc0, hc_sub, show 1 - starRingEnd ℂ ρ ≠ 0 from hsr0]
  ring

theorem norm_liCayley_stripReflect {ρ : ℂ} (hρ0 : ρ ≠ 0) (hρ1 : ρ ≠ 1) :
    ‖liCayley (stripReflect ρ)‖ = ‖liCayley ρ‖⁻¹ := by
  rw [liCayley_stripReflect hρ0 hρ1, norm_inv, Complex.norm_conj]

/-! ## 2. Angle-Free Simultaneous `3 × 3` Box Pigeonhole on the Unit Torus -/

/-- Coarse 3-bucket partition of `[-1, 1]` of width `2 / 3`:
`[-1, -1/3]`, `(-1/3, 1/3]`, and `(1/3, 1]`. -/
noncomputable def box3 (x : ℝ) : Fin 3 :=
  if x ≤ -1 / 3 then 0 else if x ≤ 1 / 3 then 1 else 2

private theorem abs_sub_le_two_thirds_of_box3_eq {x y : ℝ}
    (hx : -1 ≤ x ∧ x ≤ 1) (hy : -1 ≤ y ∧ y ≤ 1) (heq : box3 x = box3 y) :
    (x - y) ^ 2 ≤ (2 / 3 : ℝ) ^ 2 := by
  unfold box3 at heq
  have hbounds : -2 / 3 ≤ x - y ∧ x - y ≤ 2 / 3 := by
    split_ifs at heq with hx1 hx2 hy1 hy2 hy2'
    · exact ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩
    · exact absurd (Fin.ext_iff.mp heq) (by decide)
    · exact absurd (Fin.ext_iff.mp heq) (by decide)
    · exact absurd (Fin.ext_iff.mp heq) (by decide)
    · exact ⟨by linarith, by linarith⟩
    · exact absurd (Fin.ext_iff.mp heq) (by decide)
    · exact absurd (Fin.ext_iff.mp heq) (by decide)
    · exact absurd (Fin.ext_iff.mp heq) (by decide)
    · exact ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩
  nlinarith [hbounds.1, hbounds.2]

private theorem unit_mul_conj_re_ge_five_ninths {w₁ w₂ : ℂ}
    (hw₁ : ‖w₁‖ = 1) (hw₂ : ‖w₂‖ = 1)
    (hre : box3 w₁.re = box3 w₂.re) (him : box3 w₁.im = box3 w₂.im) :
    5 / 9 ≤ (w₂ * starRingEnd ℂ w₁).re := by
  have hsq₁ : w₁.re ^ 2 + w₁.im ^ 2 = 1 := by
    have h := Complex.sq_norm w₁
    rw [hw₁, one_pow, Complex.normSq_apply] at h
    nlinarith
  have hsq₂ : w₂.re ^ 2 + w₂.im ^ 2 = 1 := by
    have h := Complex.sq_norm w₂
    rw [hw₂, one_pow, Complex.normSq_apply] at h
    nlinarith
  have hre_b₁ : -1 ≤ w₁.re ∧ w₁.re ≤ 1 := by
    have h := Complex.abs_re_le_norm w₁
    rw [hw₁, abs_le] at h
    exact h
  have hre_b₂ : -1 ≤ w₂.re ∧ w₂.re ≤ 1 := by
    have h := Complex.abs_re_le_norm w₂
    rw [hw₂, abs_le] at h
    exact h
  have him_b₁ : -1 ≤ w₁.im ∧ w₁.im ≤ 1 := by
    have h := Complex.abs_im_le_norm w₁
    rw [hw₁, abs_le] at h
    exact h
  have him_b₂ : -1 ≤ w₂.im ∧ w₂.im ≤ 1 := by
    have h := Complex.abs_im_le_norm w₂
    rw [hw₂, abs_le] at h
    exact h
  have hd_re : (w₂.re - w₁.re) ^ 2 ≤ (2 / 3 : ℝ) ^ 2 :=
    abs_sub_le_two_thirds_of_box3_eq hre_b₂ hre_b₁ hre.symm
  have hd_im : (w₂.im - w₁.im) ^ 2 ≤ (2 / 3 : ℝ) ^ 2 :=
    abs_sub_le_two_thirds_of_box3_eq him_b₂ him_b₁ him.symm
  have hmul_re : (w₂ * starRingEnd ℂ w₁).re = w₂.re * w₁.re + w₂.im * w₁.im := by
    simp [Complex.mul_re]
  rw [hmul_re]
  nlinarith [hsq₁, hsq₂, hd_re, hd_im]

/-- **Simultaneous Unit-Circle Alignment Lemma:**
Given `k` unit-modulus complex numbers `u : Fin k → ℂ` (`‖u i‖ = 1`) and any base step `M ≥ 1`,
there exists a positive multiplier `1 ≤ d ≤ 9 ^ k` such that at `n = M * d`,
`5 / 9 ≤ ((u i) ^ (M * d)).re` holds for **every** `i : Fin k` simultaneously. -/
theorem exists_mul_pow_re_ge_five_ninths {k : ℕ} (u : Fin k → ℂ)
    (hu : ∀ i : Fin k, ‖u i‖ = 1) (M : ℕ) :
    ∃ d : ℕ, 1 ≤ d ∧ ∀ i : Fin k, 5 / 9 ≤ ((u i) ^ (M * d)).re := by
  let cell : Fin (9 ^ k + 1) → (Fin k → Fin 3 × Fin 3) :=
    fun t i => (box3 (((u i ^ M) ^ (t : ℕ)).re), box3 (((u i ^ M) ^ (t : ℕ)).im))
  have hcard : Fintype.card (Fin k → Fin 3 × Fin 3) < Fintype.card (Fin (9 ^ k + 1)) := by
    simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin]
    norm_num
  obtain ⟨t₁, t₂, hne, hcell⟩ := Fintype.exists_ne_map_eq_of_card_lt cell hcard
  have hwlog : ∃ a b : ℕ, a < b ∧
      ∀ i : Fin k,
        box3 (((u i ^ M) ^ a).re) = box3 (((u i ^ M) ^ b).re) ∧
        box3 (((u i ^ M) ^ a).im) = box3 (((u i ^ M) ^ b).im) := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · refine ⟨t₁.1, t₂.1, hlt, fun i => ?_⟩
      have hi := congrFun hcell i
      exact ⟨congrArg Prod.fst hi, congrArg Prod.snd hi⟩
    · refine ⟨t₂.1, t₁.1, hgt, fun i => ?_⟩
      have hi := (congrFun hcell i).symm
      exact ⟨congrArg Prod.fst hi, congrArg Prod.snd hi⟩
  rcases hwlog with ⟨a, b, hab, hboxes⟩
  refine ⟨b - a, by omega, fun i => ?_⟩
  let z : ℂ := u i ^ M
  have hz : ‖z‖ = 1 := by
    dsimp [z]
    rw [norm_pow, hu i, one_pow]
  have hw₁ : ‖z ^ a‖ = 1 := by rw [norm_pow, hz, one_pow]
  have hw₂ : ‖z ^ b‖ = 1 := by rw [norm_pow, hz, one_pow]
  have hza_conj : z ^ a * starRingEnd ℂ (z ^ a) = 1 := by
    rw [mul_comm, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_eq_one,
      ← Complex.sq_norm, hw₁, one_pow]
  have hquot : z ^ b * starRingEnd ℂ (z ^ a) = z ^ (b - a) := by
    have hsplit : b = (b - a) + a := (Nat.sub_add_cancel hab.le).symm
    calc
      z ^ b * starRingEnd ℂ (z ^ a)
          = (z ^ (b - a) * z ^ a) * starRingEnd ℂ (z ^ a) := by rw [← pow_add, ← hsplit]
      _ = z ^ (b - a) * (z ^ a * starRingEnd ℂ (z ^ a)) := by ring
      _ = z ^ (b - a) * 1 := by rw [hza_conj]
      _ = z ^ (b - a) := mul_one _
  have hpow_eq : (u i) ^ (M * (b - a)) = z ^ (b - a) := by
    dsimp [z]
    rw [← pow_mul]
  rw [hpow_eq, ← hquot]
  exact unit_mul_conj_re_ge_five_ninths hw₁ hw₂ (hboxes i).1 (hboxes i).2

/-! ## 3. Finite-Multiset Li Sequence & `UltimatePositivity` Equivalence -/

/-- The real-valued Li sequence associated to any finite complex multiset `Z`:
`liSeq Z n = ∑_{ρ ∈ Z} (1 - Re((1 - 1 / ρ)^n))`. -/
noncomputable def liSeq (Z : Multiset ℂ) (n : ℕ) : ℝ :=
  (Z.map (fun ρ => 1 - ((liCayley ρ) ^ n).re)).sum

private theorem list_map_sum_eq_fin_sum {α : Type*} (L : List α) (f : α → ℝ) :
    (L.map f).sum = ∑ j : Fin L.length, f (L.get j) := by
  induction L with
  | nil => simp
  | cons hd tl ih =>
    rw [List.map_cons, List.sum_cons, ih]
    exact (Fin.sum_univ_succ (fun j : Fin (tl.length + 1) => f ((hd :: tl).get j))).symm

/-- **Core Finite-Multiset Li–Cayley Positivity & `UltimatePositivity` Theorem:**
Let `Z : Multiset ℂ` be any finite multiset of points in the open critical strip `0 < ρ.re < 1`
that is closed under the strip involution `ρ ↦ 1 - starRingEnd ℂ ρ` (`stripReflect`). Then the
following three conditions are mutually equivalent:
1. Every element `ρ ∈ Z` lies on the critical line `ρ.re = 1 / 2`.
2. Global Li positivity holds: `∀ n : ℕ, 0 ≤ liSeq Z n`.
3. `UltimatePositivity` (eventual nonnegativity) holds: `∀ᶠ n in Filter.atTop, 0 ≤ liSeq Z n`. -/
theorem multiset_liPositivity_iff_all_re_eq_half (Z : Multiset ℂ)
    (hstrip : ∀ ρ ∈ Z, 0 < ρ.re ∧ ρ.re < 1)
    (hsym : ∀ ρ ∈ Z, stripReflect ρ ∈ Z) :
    ((∀ ρ ∈ Z, ρ.re = 1 / 2) ↔ (∀ n : ℕ, 0 ≤ liSeq Z n)) ∧
      ((∀ n : ℕ, 0 ≤ liSeq Z n) ↔ (∀ᶠ n in Filter.atTop, 0 ≤ liSeq Z n)) := by
  have h12 : (∀ ρ ∈ Z, ρ.re = 1 / 2) → (∀ n : ℕ, 0 ≤ liSeq Z n) := by
    intro hhalf n
    unfold liSeq
    refine Multiset.sum_nonneg ?_
    intro x hx
    rw [Multiset.mem_map] at hx
    rcases hx with ⟨ρ, hρZ, rfl⟩
    have hρ0 : ρ ≠ 0 := by
      intro h0
      have hpos := (hstrip ρ hρZ).1
      rw [h0, zero_re] at hpos
      exact lt_irrefl 0 hpos
    have hnorm1 : ‖liCayley ρ‖ = 1 := (norm_liCayley_eq_one_iff hρ0).mpr (hhalf ρ hρZ)
    have hre_le : ((liCayley ρ) ^ n).re ≤ 1 := by
      calc
        ((liCayley ρ) ^ n).re ≤ ‖(liCayley ρ) ^ n‖ := Complex.re_le_norm _
        _ = ‖liCayley ρ‖ ^ n := norm_pow _ _
        _ = 1 := by rw [hnorm1, one_pow]
    linarith
  have h23 : (∀ n : ℕ, 0 ≤ liSeq Z n) → (∀ᶠ n in Filter.atTop, 0 ≤ liSeq Z n) :=
    Filter.Eventually.of_forall
  have h31 : (∀ᶠ n in Filter.atTop, 0 ≤ liSeq Z n) → (∀ ρ ∈ Z, ρ.re = 1 / 2) := by
    intro hEv
    by_contra hNotAll
    push Not at hNotAll
    rcases hNotAll with ⟨ρ₀, hρ₀Z, hρ₀_ne⟩
    -- Construct an element ρ₁ ∈ Z with ρ₁.re < 1 / 2, hence 1 < ‖liCayley ρ₁‖
    have hex_gt1 : ∃ ρ₁ ∈ Z, 1 < ‖liCayley ρ₁‖ := by
      rcases lt_or_gt_of_ne hρ₀_ne with hlt | hgt
      · have hρ₀_ne0 : ρ₀ ≠ 0 := by
          intro h0
          have hp := (hstrip ρ₀ hρ₀Z).1
          rw [h0, zero_re] at hp
          exact lt_irrefl 0 hp
        exact ⟨ρ₀, hρ₀Z, (one_lt_norm_liCayley_iff hρ₀_ne0).mpr hlt⟩
      · let ρ₁ := stripReflect ρ₀
        have hρ₁Z : ρ₁ ∈ Z := hsym ρ₀ hρ₀Z
        have hρ₁_ne0 : ρ₁ ≠ 0 := by
          intro h0
          have hp := (hstrip ρ₁ hρ₁Z).1
          rw [h0, zero_re] at hp
          exact lt_irrefl 0 hp
        have hρ₁_lt : ρ₁.re < 1 / 2 := by
          dsimp [ρ₁]
          rw [stripReflect_re]
          linarith
        exact ⟨ρ₁, hρ₁Z, (one_lt_norm_liCayley_iff hρ₁_ne0).mpr hρ₁_lt⟩
    rcases hex_gt1 with ⟨ρ₁, hρ₁Z, hρ₁_gt1⟩
    -- Induct Z to a concrete list L preserving exact multiplicities
    rcases Quot.exists_rep Z with ⟨L, hL_eq⟩
    subst hL_eq
    have hρ₁L : ρ₁ ∈ L := Multiset.mem_coe.mp hρ₁Z
    obtain ⟨idx₁, hidx₁⟩ := List.mem_iff_get.mp hρ₁L
    let U : Finset (Fin L.length) := Finset.univ
    have hU_ne : U.Nonempty := ⟨idx₁, Finset.mem_univ idx₁⟩
    let norms : Finset ℝ := U.image (fun j => ‖liCayley (L.get j)‖)
    let R : ℝ := norms.max' (hU_ne.image _)
    have hR_ge : ∀ j : Fin L.length, ‖liCayley (L.get j)‖ ≤ R := fun j =>
      Finset.le_max' norms _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
    have hR_gt1 : 1 < R := by
      have hle : ‖liCayley ρ₁‖ ≤ R := by
        rw [← hidx₁]
        exact hR_ge idx₁
      exact lt_of_lt_of_le hρ₁_gt1 hle
    have hR_pos : 0 < R := lt_trans zero_lt_one hR_gt1
    obtain ⟨j_max, _, hj_max⟩ :=
      Finset.mem_image.mp (Finset.max'_mem norms (hU_ne.image _))
    let D : Finset (Fin L.length) := U.filter (fun j => ‖liCayley (L.get j)‖ = R)
    let S : Finset (Fin L.length) := U.filter (fun j => ¬ (‖liCayley (L.get j)‖ = R))
    have hD_ne : D.Nonempty := ⟨j_max, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj_max⟩⟩
    have hD_card_ge1 : (1 : ℝ) ≤ (D.card : ℝ) := by
      exact_mod_cast Finset.Nonempty.card_pos hD_ne
    -- Subdominant contraction ratio 0 ≤ q < 1
    let q : ℝ :=
      if hS : S.Nonempty then ((S.image (fun j => ‖liCayley (L.get j)‖)).max' (hS.image _)) / R
      else 0
    have hq_nonneg : 0 ≤ q := by
      dsimp only [q]
      split_ifs with hS
      · obtain ⟨j₀, hj₀S, _⟩ := Finset.mem_image.mp
          (Finset.max'_mem (S.image (fun j => ‖liCayley (L.get j)‖)) (hS.image _))
        have hle := Finset.le_max' (S.image (fun j => ‖liCayley (L.get j)‖))
          ‖liCayley (L.get j₀)‖ (Finset.mem_image_of_mem _ hj₀S)
        exact div_nonneg (le_trans (norm_nonneg _) hle) hR_pos.le
      · norm_num
    have hq_lt1 : q < 1 := by
      dsimp only [q]
      split_ifs with hS
      · rw [div_lt_one hR_pos]
        obtain ⟨j_s, hj_sS, hj_s_eq⟩ := Finset.mem_image.mp
          (Finset.max'_mem (S.image (fun j => ‖liCayley (L.get j)‖)) (hS.image _))
        rw [← hj_s_eq]
        have hne_R : ‖liCayley (L.get j_s)‖ ≠ R := (Finset.mem_filter.mp hj_sS).2
        exact lt_of_le_of_ne (hR_ge j_s) hne_R
      · exact zero_lt_one
    have hsub_bound : ∀ j ∈ S, ‖liCayley (L.get j)‖ ≤ q * R := by
      intro j hjS
      dsimp only [q]
      split_ifs with hS
      · rw [div_mul_cancel₀ _ hR_pos.ne']
        exact Finset.le_max' (S.image (fun i => ‖liCayley (L.get i)‖)) ‖liCayley (L.get j)‖
          (Finset.mem_image_of_mem (fun i => ‖liCayley (L.get i)‖) hjS)
      · exact absurd ⟨j, hjS⟩ hS
    -- Asymptotic thresholds for q^m → 0 and R^m → +∞
    rw [Filter.eventually_atTop] at hEv
    rcases hEv with ⟨N₀, hN₀⟩
    have hq_tend : Tendsto (fun m : ℕ => (S.card : ℝ) * q ^ m) atTop (nhds 0) := by
      simpa only [mul_zero] using
        (tendsto_const_nhds (x := (S.card : ℝ))).mul
          (tendsto_pow_atTop_nhds_zero_of_lt_one hq_nonneg hq_lt1)
    have hq_ev : ∀ᶠ m in atTop, (S.card : ℝ) * q ^ m < 2 / 9 :=
      hq_tend.eventually (gt_mem_nhds (by norm_num))
    rw [Filter.eventually_atTop] at hq_ev
    rcases hq_ev with ⟨M₁, hM₁⟩
    have hR_tend : Tendsto (fun m : ℕ => R ^ m) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt hR_gt1
    have hR_ev : ∀ᶠ m in atTop, 3 * (L.length : ℝ) + 1 ≤ R ^ m :=
      hR_tend.eventually_ge_atTop (3 * (L.length : ℝ) + 1)
    rw [Filter.eventually_atTop] at hR_ev
    rcases hR_ev with ⟨M₂, hM₂⟩
    let M : ℕ := max (max N₀ 1) (max M₁ M₂)
    have hM_ge_N₀ : N₀ ≤ M := le_trans (le_max_left N₀ 1) (le_max_left _ _)
    have hM_ge1 : 1 ≤ M := le_trans (le_max_right N₀ 1) (le_max_left _ _)
    have hM_ge_M₁ : M₁ ≤ M := le_trans (le_max_left M₁ M₂) (le_max_right _ _)
    have hM_ge_M₂ : M₂ ≤ M := le_trans (le_max_right M₁ M₂) (le_max_right _ _)
    -- Index D by Fin D.card and apply simultaneous unit-circle alignment at base step M
    let eD : Fin (Fintype.card {x // x ∈ D}) ≃ {x // x ∈ D} := (Fintype.equivFin _).symm
    let u : Fin (Fintype.card {x // x ∈ D}) → ℂ :=
      fun i => liCayley (L.get (eD i).1) / (R : ℂ)
    have hu : ∀ i, ‖u i‖ = 1 := by
      intro i
      change ‖liCayley (L.get (eD i).1) / (R : ℂ)‖ = 1
      have hiD : (eD i).1 ∈ D := (eD i).2
      have hnormR : ‖liCayley (L.get (eD i).1)‖ = R := (Finset.mem_filter.mp hiD).2
      rw [norm_div, hnormR, Complex.norm_real, Real.norm_of_nonneg hR_pos.le,
        div_self hR_pos.ne']
    obtain ⟨d, hd1, halign⟩ := exists_mul_pow_re_ge_five_ninths u hu M
    let n : ℕ := M * d
    have hn_ge_M : M ≤ n := Nat.le_mul_of_pos_right M (by omega)
    have hn_ge_N₀ : N₀ ≤ n := le_trans hM_ge_N₀ hn_ge_M
    have hn_ge_M₁ : M₁ ≤ n := le_trans hM_ge_M₁ hn_ge_M
    have hn_ge_M₂ : M₂ ≤ n := le_trans hM_ge_M₂ hn_ge_M
    -- Evaluate upper bound on liSeq (L : Multiset ℂ) n
    have hli_eq : liSeq (L : Multiset ℂ) n =
        (L.length : ℝ) - ∑ j : Fin L.length, ((liCayley (L.get j)) ^ n).re := by
      unfold liSeq
      rw [Multiset.map_coe, Multiset.sum_coe, list_map_sum_eq_fin_sum, Finset.sum_sub_distrib]
      simp
    have hsplit_sum :
        (∑ j : Fin L.length, ((liCayley (L.get j)) ^ n).re) =
          (∑ j ∈ D, ((liCayley (L.get j)) ^ n).re) +
            (∑ j ∈ S, ((liCayley (L.get j)) ^ n).re) :=
      (Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun j : Fin L.length => ‖liCayley (L.get j)‖ = R)
        (fun j : Fin L.length => ((liCayley (L.get j)) ^ n).re)).symm
    have hRn_pos : 0 < R ^ n := pow_pos hR_pos n
    have hD_lower : (D.card : ℝ) * ((5 / 9 : ℝ) * R ^ n) ≤
        ∑ j ∈ D, ((liCayley (L.get j)) ^ n).re := by
      have hterm : ∀ j ∈ D, (5 / 9 : ℝ) * R ^ n ≤ ((liCayley (L.get j)) ^ n).re := by
        intro j hjD
        let idx : Fin (Fintype.card {x // x ∈ D}) := eD.symm ⟨j, hjD⟩
        have heD_idx : (eD idx).1 = j := by simp [idx]
        have hu_eq : liCayley (L.get j) = (R : ℂ) * u idx := by
          change liCayley (L.get j) = (R : ℂ) * (liCayley (L.get (eD idx).1) / (R : ℂ))
          rw [heD_idx]
          have hR_c : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR_pos.ne'
          exact (mul_div_cancel₀ _ hR_c).symm
        have hre_pow : ((liCayley (L.get j)) ^ n).re = R ^ n * ((u idx) ^ n).re := by
          rw [hu_eq, mul_pow, ← Complex.ofReal_pow, Complex.re_ofReal_mul]
        rw [hre_pow, mul_comm (5 / 9 : ℝ) (R ^ n)]
        exact mul_le_mul_of_nonneg_left (halign idx) hRn_pos.le
      simpa [nsmul_eq_mul] using Finset.card_nsmul_le_sum D _ _ hterm
    have hS_lower : - ((S.card : ℝ) * (q ^ n * R ^ n)) ≤
        ∑ j ∈ S, ((liCayley (L.get j)) ^ n).re := by
      have hneg_le : ∑ j ∈ S, (- (q ^ n * R ^ n)) ≤
          ∑ j ∈ S, ((liCayley (L.get j)) ^ n).re := by
        refine Finset.sum_le_sum fun j hjS => ?_
        have hnorm_le : ‖(liCayley (L.get j)) ^ n‖ ≤ q ^ n * R ^ n := by
          rw [norm_pow, ← mul_pow]
          exact pow_le_pow_left₀ (norm_nonneg _) (hsub_bound j hjS) n
        have habs : |((liCayley (L.get j)) ^ n).re| ≤ q ^ n * R ^ n :=
          le_trans (Complex.abs_re_le_norm _) hnorm_le
        exact (abs_le.mp habs).1
      simpa [nsmul_eq_mul] using hneg_le
    have hD_ge_one : (5 / 9 : ℝ) * R ^ n ≤ (D.card : ℝ) * ((5 / 9 : ℝ) * R ^ n) := by
      nlinarith [hD_card_ge1, hRn_pos]
    have hSq_lt : (S.card : ℝ) * q ^ n < 2 / 9 := hM₁ n hn_ge_M₁
    have hR_large : 3 * (L.length : ℝ) + 1 ≤ R ^ n := hM₂ n hn_ge_M₂
    have hli_neg : liSeq (L : Multiset ℂ) n < 0 := by
      rw [hli_eq, hsplit_sum]
      have h1 : (S.card : ℝ) * (q ^ n * R ^ n) < (2 / 9 : ℝ) * R ^ n := by
        have : ((S.card : ℝ) * q ^ n) * R ^ n < (2 / 9 : ℝ) * R ^ n :=
          mul_lt_mul_of_pos_right hSq_lt hRn_pos
        linarith
      linarith [hD_lower, hS_lower, hD_ge_one, h1, hR_large]
    exact absurd (hN₀ n hn_ge_N₀) (not_le.mpr hli_neg)
  exact ⟨⟨h12, fun h => h31 (h23 h)⟩, ⟨h23, fun h => h12 (h31 h)⟩⟩

/-! ## 4. Complex Dirichlet `L`-Function Conjugation Symmetry & Cross-Lab GRH Bridge -/

/-- Verbatim archimedean-completed functional-equation formulation of primitive Dirichlet GRH from
`CrossLabGRHBridge.CompletedLFunctionGRH` (which `CrossLabGRHBridge` proves mutually equivalent to
`SernauHalfPlaneGRH`, `SernauPaperLibStripAllGRH`, `SernauStripPrimitiveGRH`, and
`FormalConjecturesFullPlaneGRH`). -/
def CompletedLFunctionGRH : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
    χ.IsPrimitive → ∀ s : ℂ, (q ≠ 1 ∨ (s ≠ 0 ∧ s ≠ 1)) →
      χ.completedLFunction s = 0 → s.re = 1 / 2

/-- For every complex Dirichlet character `χ` mod `N` (`[NeZero N]`) and every residue `x : ZMod N`,
`conj (χ x) = χ⁻¹ x` (since `χ x` is either `0` on non-units or a root of unity of norm `1`). -/
theorem conj_dirichletCharacter_apply {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (x : ZMod N) : starRingEnd ℂ (χ x) = χ⁻¹ x := by
  by_cases hx : IsUnit x
  · rcases hx with ⟨u, rfl⟩
    have hpow : (χ (u : ZMod N)) ^ Fintype.card (ZMod N)ˣ = 1 := by
      rw [← map_pow, ← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one, MulChar.map_one]
    have hnorm_pow : ‖χ (u : ZMod N)‖ ^ Fintype.card (ZMod N)ˣ = 1 := by
      rw [← norm_pow, hpow, norm_one]
    have hcard_ne : Fintype.card (ZMod N)ˣ ≠ 0 := Fintype.card_ne_zero
    have hnorm1 : ‖χ (u : ZMod N)‖ = 1 :=
      (pow_eq_one_iff_of_nonneg (norm_nonneg _) hcard_ne).mp hnorm_pow
    have hmul : starRingEnd ℂ (χ (u : ZMod N)) * χ (u : ZMod N) = 1 := by
      rw [← Complex.normSq_eq_conj_mul_self, Complex.ofReal_eq_one,
        ← Complex.sq_norm, hnorm1, one_pow]
    have hne0 : χ (u : ZMod N) ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hnorm1
      norm_num at hnorm1
    rw [MulChar.inv_apply_eq_inv']
    exact eq_inv_of_mul_eq_one_left hmul
  · rw [MulChar.map_nonunit χ hx, MulChar.map_nonunit χ⁻¹ hx, map_zero]

/-- **Schwarz Conjugation Symmetry for Complex Dirichlet `L`-Functions (`s ≠ 1`):**
For every Dirichlet character `χ` mod `N` (`[NeZero N]`) — including complex non-quadratic
characters `χ ≠ χ⁻¹` — and every `s ≠ 1`,
`χ⁻¹.LFunction (starRingEnd ℂ s) = starRingEnd ℂ (χ.LFunction s)`. -/
theorem LFunction_inv_conj {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {s : ℂ} (hs : s ≠ 1) :
    χ⁻¹.LFunction (starRingEnd ℂ s) = starRingEnd ℂ (χ.LFunction s) := by
  have hcs : starRingEnd ℂ s ≠ 1 := by
    intro h1
    apply hs
    simpa using congrArg (starRingEnd ℂ) h1
  have hg_an : AnalyticOnNhd ℂ (fun z => starRingEnd ℂ (χ.LFunction (starRingEnd ℂ z))) {1}ᶜ :=
    DifferentiableOn.analyticOnNhd
      (fun z hz =>
        (differentiableAt_conj_conj_iff.mpr <|
          DirichletCharacter.differentiableAt_LFunction χ (starRingEnd ℂ z) <|
            Or.inl ((map_ne_one_iff _ (starRingEnd ℂ).injective).mpr hz)).differentiableWithinAt)
      isOpen_compl_singleton
  have hf_an : AnalyticOnNhd ℂ (χ⁻¹.LFunction) {1}ᶜ :=
    DifferentiableOn.analyticOnNhd
      (fun z hz => (DirichletCharacter.differentiableAt_LFunction χ⁻¹ z (Or.inl hz)).differentiableWithinAt)
      isOpen_compl_singleton
  have hgz : ∀ z : ℂ, 1 < z.re →
      starRingEnd ℂ (χ.LFunction (starRingEnd ℂ z)) = χ⁻¹.LFunction z := by
    intro z hz
    have hcz : 1 < (starRingEnd ℂ z).re := by simpa using hz
    rw [DirichletCharacter.LFunction_eq_LSeries χ hcz,
      DirichletCharacter.LFunction_eq_LSeries χ⁻¹ hz]
    unfold LSeries
    rw [conj_tsum]
    refine tsum_congr fun n => ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · simp only [LSeries.term_of_ne_zero hn, map_div₀]
      rw [conj_dirichletCharacter_apply χ (n : ZMod N),
        ← Complex.conj_cpow (n : ℂ) z (by rw [Complex.natCast_arg]; positivity),
        Complex.conj_natCast]
  have hnhds : {z : ℂ | (1 : ℝ) < z.re} ∈ nhds (2 : ℂ) :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show (2 : ℂ) ∈ {z : ℂ | (1 : ℝ) < z.re} by simp)
  have heq : Set.EqOn (fun z => starRingEnd ℂ (χ.LFunction (starRingEnd ℂ z))) (χ⁻¹.LFunction) {1}ᶜ :=
    hg_an.eqOn_of_preconnected_of_eventuallyEq hf_an
      (isConnected_compl_singleton_of_one_lt_rank (by simp) (1 : ℂ)).isPreconnected
      (by simp : (2 : ℂ) ∈ ({1}ᶜ : Set ℂ))
      (Filter.eventually_of_mem hnhds (fun z hz => hgz z hz))
  have hval := heq hcs
  simp only [RingHomCompTriple.comp_apply, RingHom.id_apply] at hval
  exact hval.symm

private theorem gammaFactor_ne_zero_of_re_pos {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) {s : ℂ} (hs : 0 < s.re) :
    χ.gammaFactor s ≠ 0 := by
  rcases χ.even_or_odd with hE | hO
  · rw [hE.gammaFactor_def]
    exact Complex.Gammaℝ_ne_zero_of_re_pos hs
  · rw [hO.gammaFactor_def]
    refine Complex.Gammaℝ_ne_zero_of_re_pos ?_
    simp only [add_re, one_re]
    linarith

/-- **Unconditional Critical-Strip Confinement & `1 - conj ρ` Involution of Primitive `Λ(s, χ)` Zeros:**
Every non-pole zero `ρ` of `χ.completedLFunction` for a primitive Dirichlet character `χ` mod `q`:
1. Lies strictly inside the open critical strip `0 < ρ.re < 1` (hence `ρ ∉ {0, 1}` unconditionally),
2. Maps under `stripReflect ρ = 1 - starRingEnd ℂ ρ` to another non-pole zero
   `χ.completedLFunction (stripReflect ρ) = 0` inside `0 < (stripReflect ρ).re < 1`. -/
theorem primitive_completedLFunction_zero_strip_and_involution {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) {ρ : ℂ}
    (hpoles : q ≠ 1 ∨ (ρ ≠ 0 ∧ ρ ≠ 1)) (hzero : χ.completedLFunction ρ = 0) :
    (0 < ρ.re ∧ ρ.re < 1) ∧
      (q ≠ 1 ∨ (stripReflect ρ ≠ 0 ∧ stripReflect ρ ≠ 1)) ∧
      χ.completedLFunction (stripReflect ρ) = 0 := by
  -- 1. Unconditional confinement to 0 < ρ.re < 1
  have hnot_ge1 : ¬ (1 ≤ ρ.re) := by
    intro hge1
    have hχs : χ ≠ 1 ∨ ρ ≠ 1 := by
      rcases eq_or_ne q 1 with rfl | hq
      · exact Or.inr (hpoles.resolve_left (by decide)).2
      · refine Or.inl (fun h1 => hq ?_)
        have hcond : χ.conductor = 1 := by rw [h1]; exact DirichletCharacter.conductor_one
        rw [DirichletCharacter.IsPrimitive] at hχ
        exact hχ.symm.trans hcond
    exact DirichletCharacter.completedLFunction_ne_zero_of_one_le_re χ hχs hge1 hzero
  have hρ_lt1 : ρ.re < 1 := not_le.mp hnot_ge1
  have hfeq := hχ.completedLFunction_one_sub (1 - ρ)
  rw [sub_sub_cancel, hzero] at hfeq
  have hq_ne : (q : ℂ) ^ (1 - ρ - 1 / 2) ≠ 0 := by
    rw [Complex.cpow_ne_zero_iff]
    exact Or.inl (Nat.cast_ne_zero.mpr (NeZero.ne q))
  have hcoeff_ne : (q : ℂ) ^ (1 - ρ - 1 / 2) * χ.rootNumber ≠ 0 :=
    mul_ne_zero hq_ne (DirichletCharacter.rootNumber_ne_zero hχ)
  have hcomp_inv : χ⁻¹.completedLFunction (1 - ρ) = 0 :=
    (mul_eq_zero.mp hfeq.symm).resolve_left hcoeff_ne
  have hnot_le0 : ¬ (ρ.re ≤ 0) := by
    intro hle0
    have h1s_ge1 : 1 ≤ (1 - ρ).re := by
      simp only [sub_re, one_re]
      linarith
    have hχinv_s : χ⁻¹ ≠ 1 ∨ 1 - ρ ≠ 1 := by
      rcases eq_or_ne q 1 with rfl | hq
      · refine Or.inr (fun h1 => (hpoles.resolve_left (by decide)).1 (sub_eq_self.mp h1))
      · refine Or.inl (fun h1 => hq ?_)
        have hχ1 : χ = 1 := inv_eq_one.mp h1
        have hcond : χ.conductor = 1 := by rw [hχ1]; exact DirichletCharacter.conductor_one
        rw [DirichletCharacter.IsPrimitive] at hχ
        exact hχ.symm.trans hcond
    exact DirichletCharacter.completedLFunction_ne_zero_of_one_le_re χ⁻¹ hχinv_s h1s_ge1 hcomp_inv
  have hρ_gt0 : 0 < ρ.re := not_le.mp hnot_le0
  -- 2. Strip confinement & non-pole guard for stripReflect ρ
  have hsr_strip : 0 < (stripReflect ρ).re ∧ (stripReflect ρ).re < 1 :=
    stripReflect_in_strip hρ_gt0 hρ_lt1
  have hsr_ne0 : stripReflect ρ ≠ 0 := by
    intro h0
    have hp := hsr_strip.1
    rw [h0, zero_re] at hp
    exact lt_irrefl 0 hp
  have hsr_ne1 : stripReflect ρ ≠ 1 := by
    intro h1
    have hp := hsr_strip.2
    rw [h1, one_re] at hp
    exact lt_irrefl 1 hp
  -- 3. Deduce χ.completedLFunction (stripReflect ρ) = 0 via LFunction_inv_conj at z = 1 - ρ
  have h1ρ_gt0 : 0 < (1 - ρ).re := by
    simp only [sub_re, one_re]
    linarith
  have h1ρ_ne0 : 1 - ρ ≠ 0 := by
    intro h0
    rw [h0, zero_re] at h1ρ_gt0
    exact lt_irrefl 0 h1ρ_gt0
  have h1ρ_ne1 : 1 - ρ ≠ 1 := by
    intro h1
    have h0 : ρ = 0 := sub_eq_self.mp h1
    rw [h0, zero_re] at hρ_gt0
    exact lt_irrefl 0 hρ_gt0
  have hLinv_zero : χ⁻¹.LFunction (1 - ρ) = 0 := by
    rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ⁻¹ (1 - ρ) (Or.inl h1ρ_ne0),
      hcomp_inv, zero_div]
  have hsr_eq_conj : stripReflect ρ = starRingEnd ℂ (1 - ρ) := by
    unfold stripReflect
    rw [map_sub, map_one]
  have hL_sr_zero : χ.LFunction (stripReflect ρ) = 0 := by
    have hconj := LFunction_inv_conj χ⁻¹ h1ρ_ne1
    rw [inv_inv, ← hsr_eq_conj, hLinv_zero, map_zero] at hconj
    exact hconj
  have hγ_sr_ne : χ.gammaFactor (stripReflect ρ) ≠ 0 :=
    gammaFactor_ne_zero_of_re_pos χ hsr_strip.1
  have hdiv_sr :=
    DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ (stripReflect ρ) (Or.inl hsr_ne0)
  rw [hL_sr_zero] at hdiv_sr
  have hcomp_sr_zero : χ.completedLFunction (stripReflect ρ) = 0 :=
    (div_eq_zero_iff.mp hdiv_sr.symm).resolve_right hγ_sr_ne
  exact ⟨⟨hρ_gt0, hρ_lt1⟩, Or.inr ⟨hsr_ne0, hsr_ne1⟩, hcomp_sr_zero⟩

/-- Predicate certifying that `Z : Multiset ℂ` is a finite multiset of non-pole zeros of
`χ.completedLFunction` closed under the critical-strip reflection `stripReflect`. -/
def IsPrimitiveLZeroMultiset {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (Z : Multiset ℂ) : Prop :=
  (∀ ρ ∈ Z, (q ≠ 1 ∨ (ρ ≠ 0 ∧ ρ ≠ 1)) ∧ χ.completedLFunction ρ = 0) ∧
    (∀ ρ ∈ Z, stripReflect ρ ∈ Z)

/-- Canonical 2-element `stripReflect`-symmetric zero multiset `{ρ, 1 - conj ρ}` witnessing
non-vacuity of `IsPrimitiveLZeroMultiset χ` for every non-pole zero `ρ` of `χ.completedLFunction`. -/
noncomputable def symmetricZeroPair (ρ : ℂ) : Multiset ℂ :=
  ρ ::ₘ ({stripReflect ρ} : Multiset ℂ)

theorem isPrimitiveLZeroMultiset_symmetricZeroPair {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) {ρ : ℂ}
    (hpoles : q ≠ 1 ∨ (ρ ≠ 0 ∧ ρ ≠ 1)) (hzero : χ.completedLFunction ρ = 0) :
    IsPrimitiveLZeroMultiset χ (symmetricZeroPair ρ) := by
  obtain ⟨_, hsr_poles, hsr_zero⟩ :=
    primitive_completedLFunction_zero_strip_and_involution hχ hpoles hzero
  refine ⟨?_, ?_⟩
  · intro z hz
    rw [symmetricZeroPair, Multiset.mem_cons, Multiset.mem_singleton] at hz
    rcases hz with rfl | hsr
    · exact ⟨hpoles, hzero⟩
    · rw [hsr]
      exact ⟨hsr_poles, hsr_zero⟩
  · intro z hz
    rw [symmetricZeroPair, Multiset.mem_cons, Multiset.mem_singleton] at hz ⊢
    rcases hz with rfl | hsr
    · exact Or.inr rfl
    · rw [hsr, stripReflect_involutive]
      exact Or.inl rfl

/-- **Master Cross-Lab GRH ↔ Li–Cayley `UltimatePositivity` Bridge:**
`CompletedLFunctionGRH` (and hence all five cross-lab Dirichlet GRH formulations in
`CrossLabGRHBridge.lean`) is mutually equivalent to:
1. Pointwise Li–Cayley unit-circle localization `‖liCayley ρ‖ = 1` of every non-pole zero `ρ` of
   every primitive `χ.completedLFunction`,
2. Global nonnegativity `∀ n : ℕ, 0 ≤ liSeq Z n` of the real exponential-sum Li sequence across all
   finite `stripReflect`-symmetric zero multisets `Z`,
3. **`UltimatePositivity`** (`∀ᶠ n in Filter.atTop, 0 ≤ liSeq Z n`) of the Li sequence across all
   finite `stripReflect`-symmetric zero multisets `Z`. -/
theorem completedLFunctionGRH_iff_multiset_ultimatePositivity :
    (CompletedLFunctionGRH ↔
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
        χ.IsPrimitive → ∀ ρ : ℂ, (q ≠ 1 ∨ (ρ ≠ 0 ∧ ρ ≠ 1)) →
          χ.completedLFunction ρ = 0 → ‖liCayley ρ‖ = 1) ∧
    (CompletedLFunctionGRH ↔
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
        χ.IsPrimitive → ∀ Z : Multiset ℂ, IsPrimitiveLZeroMultiset χ Z →
          ∀ n : ℕ, 0 ≤ liSeq Z n) ∧
    (CompletedLFunctionGRH ↔
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
        χ.IsPrimitive → ∀ Z : Multiset ℂ, IsPrimitiveLZeroMultiset χ Z →
          ∀ᶠ n in Filter.atTop, 0 ≤ liSeq Z n) := by
  have h_unit : CompletedLFunctionGRH ↔
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
        χ.IsPrimitive → ∀ ρ : ℂ, (q ≠ 1 ∨ (ρ ≠ 0 ∧ ρ ≠ 1)) →
          χ.completedLFunction ρ = 0 → ‖liCayley ρ‖ = 1 := by
    constructor
    · intro hGRH q _ χ hχ ρ hpoles hzero
      have hre : ρ.re = 1 / 2 := hGRH q χ hχ ρ hpoles hzero
      have hρ0 : ρ ≠ 0 := by
        intro h0
        rw [h0, zero_re] at hre
        norm_num at hre
      exact (norm_liCayley_eq_one_iff hρ0).mpr hre
    · intro hUnit q _ χ hχ ρ hpoles hzero
      obtain ⟨⟨hgt0, _⟩, _, _⟩ :=
        primitive_completedLFunction_zero_strip_and_involution hχ hpoles hzero
      have hρ0 : ρ ≠ 0 := by
        intro h0
        rw [h0, zero_re] at hgt0
        exact lt_irrefl 0 hgt0
      exact (norm_liCayley_eq_one_iff hρ0).mp (hUnit q χ hχ ρ hpoles hzero)
  have h_global_of_grh : CompletedLFunctionGRH →
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
        χ.IsPrimitive → ∀ Z : Multiset ℂ, IsPrimitiveLZeroMultiset χ Z →
          ∀ n : ℕ, 0 ≤ liSeq Z n := by
    intro hGRH q _ χ hχ Z hZ
    have hstrip : ∀ ρ ∈ Z, 0 < ρ.re ∧ ρ.re < 1 := fun ρ hρZ =>
      (primitive_completedLFunction_zero_strip_and_involution hχ (hZ.1 ρ hρZ).1 (hZ.1 ρ hρZ).2).1
    have hhalf : ∀ ρ ∈ Z, ρ.re = 1 / 2 := fun ρ hρZ =>
      hGRH q χ hχ ρ (hZ.1 ρ hρZ).1 (hZ.1 ρ hρZ).2
    exact (multiset_liPositivity_iff_all_re_eq_half Z hstrip hZ.2).1.mp hhalf
  have h_ev_of_global :
      (∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
        χ.IsPrimitive → ∀ Z : Multiset ℂ, IsPrimitiveLZeroMultiset χ Z →
          ∀ n : ℕ, 0 ≤ liSeq Z n) →
      (∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
        χ.IsPrimitive → ∀ Z : Multiset ℂ, IsPrimitiveLZeroMultiset χ Z →
          ∀ᶠ n in Filter.atTop, 0 ≤ liSeq Z n) :=
    fun hGlob q _ χ hχ Z hZ => Filter.Eventually.of_forall (hGlob q χ hχ Z hZ)
  have h_grh_of_ev :
      (∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
        χ.IsPrimitive → ∀ Z : Multiset ℂ, IsPrimitiveLZeroMultiset χ Z →
          ∀ᶠ n in Filter.atTop, 0 ≤ liSeq Z n) →
      CompletedLFunctionGRH := by
    intro hEv q _ χ hχ ρ hpoles hzero
    let Z := symmetricZeroPair ρ
    have hZ : IsPrimitiveLZeroMultiset χ Z :=
      isPrimitiveLZeroMultiset_symmetricZeroPair hχ hpoles hzero
    have hstrip : ∀ z ∈ Z, 0 < z.re ∧ z.re < 1 := fun z hzZ =>
      (primitive_completedLFunction_zero_strip_and_involution hχ (hZ.1 z hzZ).1 (hZ.1 z hzZ).2).1
    have hEquiv := multiset_liPositivity_iff_all_re_eq_half Z hstrip hZ.2
    have hAllHalf : ∀ z ∈ Z, z.re = 1 / 2 :=
      hEquiv.1.mpr (hEquiv.2.mpr (hEv q χ hχ Z hZ))
    have hρZ : ρ ∈ Z := Multiset.mem_cons_self ρ _
    exact hAllHalf ρ hρZ
  exact ⟨h_unit,
    ⟨h_global_of_grh, fun hGlob => h_grh_of_ev (h_ev_of_global hGlob)⟩,
    ⟨fun hGRH => h_ev_of_global (h_global_of_grh hGRH), h_grh_of_ev⟩⟩

/-! ## 5. Compile-Time Transitive Foundational Dependency Check -/

section DependencyAudit

open Lean Elab Command

run_cmd do
  let targets : List Name := [
    ``LiCayleyGrhPositivityBridge.norm_liCayley_eq_one_iff,
    ``LiCayleyGrhPositivityBridge.liCayley_stripReflect,
    ``LiCayleyGrhPositivityBridge.exists_mul_pow_re_ge_five_ninths,
    ``LiCayleyGrhPositivityBridge.multiset_liPositivity_iff_all_re_eq_half,
    ``LiCayleyGrhPositivityBridge.LFunction_inv_conj,
    ``LiCayleyGrhPositivityBridge.primitive_completedLFunction_zero_strip_and_involution,
    ``LiCayleyGrhPositivityBridge.completedLFunctionGRH_iff_multiset_ultimatePositivity
  ]
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for thm in targets do
    let deps ← collectAxioms thm
    for dep in deps do
      if dep ∉ allowed then
        throwError m!"Unexpected foundational dependency in {thm}: {dep}"

end DependencyAudit

end LiCayleyGrhPositivityBridge
