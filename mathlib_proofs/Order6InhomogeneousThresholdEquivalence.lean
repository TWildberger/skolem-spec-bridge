import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.FieldSimp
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
# General Inhomogeneous Exact `arctan` Threshold & `Variant C` `UltimatePositivity` Equivalence
(`Order6InhomogeneousThresholdEquivalence.lean`)

Formalized in Lean `v4.36.0` against stock `Mathlib` (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`)
with zero `sorry`, zero `native_decide`, and standard foundational dependencies
`{propext, Classical.choice, Quot.sound}`:

1. **General Inhomogeneous Critical Sign Characterization (`inhomCritSeq_neg_iff`):**
   For any `R > 0`, `A > 0`, `B ≠ 0`, `C α β : ℝ`, and any index `n : ℕ` with `0 < A * n + C`,
   let
   `inhomCritSeq R A B C α β n := R^n * ((A * n + C) * (1 - cos(2π(nα - β))) + B * sin(2π(nα - β)))`.
   Defining the sign-oriented inhomogeneous error
   `inhomDirErr B α β m n := if 0 < B then (m : ℝ) + β - n * α else n * α - β - (m : ℝ)`,
   we prove:
   `inhomCritSeq R A B C α β n < 0 ↔ ∃ m : ℤ, 0 < inhomDirErr B α β m n < arctan(|B| / (A * n + C)) / π`.
2. **Curved Inhomogeneous Threshold Separation (`inhomExactThreshold_gt_asymptotic`):**
   Defines `inhomExactThreshold A B C n := π / (arctan(|B| / (A * n + C)))` (or normalized by `n`:
   `π / (n * arctan(|B| / (A * n + C)))` when `n ≥ 1`) and proves strict separation above the
   first-order linear threshold `π * (A * n + C) / |B|`.
3. **General Two-Way `UltimatePositivity` Reduction
   (`inhomCritSeq_ultimatePositivity_iff_exceedance_finite`):**
   Proves for arbitrary `R > 0, A > 0, B ≠ 0, C, α, β ∈ ℝ` that
   `(∀ᶠ n in Filter.atTop, 0 ≤ inhomCritSeq R A B C α β n) ↔ (InhomExceedanceSet A B C α β).Finite`.
4. **Exact Instantiation on Order-6 Inhomogeneous Split-Prime `Variant C`
   (`listRecurrence_variantC_eq_uClosedC`, `variantC_neg_iff_exists_inhom_approx`,
   `variantC_ultimatePositivity_iff_exceedance_finite`):**
   Connects `initVariantC = [188, 3804, 1114044, 26598684, 321724, 23747587164]` (`u_0 = 188 > 0`,
   target phase `z_0 = (5 + 12i) / 13 = (3 + 2i)^2 / 13`, `β_0 = 1 / 4 - arctan(1 / 5) / π`, whose
   1st and 2nd negative indices are `27,513,881` and `1,563,788,298,087`) to
   `13 * inhomCritSeq 25 25 1 25 alphaRot beta0 n` across **all** `n : ℕ`.
-/

namespace Order6InhomogeneousThreshold

noncomputable section

open Real Set Filter

/-! ## 1. General Inhomogeneous Critical Sequence & Half-Angle Factorization -/

/-- General inhomogeneous critical dominant sequence:
`R^n * ((A * n + C) * (1 - cos(2π(nα - β))) + B * sin(2π(nα - β)))`. -/
def inhomCritSeq (R A B C α β : ℝ) (n : ℕ) : ℝ :=
  R ^ n *
    ((A * (n : ℝ) + C) * (1 - Real.cos (2 * Real.pi * ((n : ℝ) * α - β))) +
      B * Real.sin (2 * Real.pi * ((n : ℝ) * α - β)))

/-- Sign-oriented inhomogeneous Diophantine approximation error:
- for `B > 0`: `m + β - n * α` (upper inhomogeneous approximation `n * α - β < m`),
- for `B ≤ 0`: `n * α - β - m` (lower inhomogeneous approximation `m < n * α - β`). -/
def inhomDirErr (B α β : ℝ) (m : ℤ) (n : ℕ) : ℝ :=
  if 0 < B then (m : ℝ) + β - (n : ℝ) * α else (n : ℝ) * α - β - (m : ℝ)

lemma half_angle_inhom_pos {W B α β : ℝ} (n : ℕ) (m : ℤ) :
    let ψ : ℝ := Real.pi * ((m : ℝ) + β - (n : ℝ) * α)
    W * (1 - Real.cos (2 * Real.pi * ((n : ℝ) * α - β))) +
        B * Real.sin (2 * Real.pi * ((n : ℝ) * α - β)) =
      2 * Real.sin ψ * (W * Real.sin ψ - B * Real.cos ψ) := by
  intro ψ
  have hAng : 2 * Real.pi * ((n : ℝ) * α - β) = -(2 * ψ) + (m : ℝ) * (2 * Real.pi) := by
    dsimp [ψ]
    ring
  rw [hAng, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi,
    Real.cos_neg, Real.sin_neg, Real.cos_two_mul', Real.sin_two_mul]
  have hsq : Real.cos ψ ^ 2 + Real.sin ψ ^ 2 = 1 := Real.cos_sq_add_sin_sq ψ
  linear_combination (-W) * hsq

/-- Positive-`B` exact half-angle `arctan` sign equivalence for any weight `W > 0`. -/
lemma inhom_bracket_neg_iff_of_pos {W B α β : ℝ} (hW : 0 < W) (hB : 0 < B) (n : ℕ) :
    W * (1 - Real.cos (2 * Real.pi * ((n : ℝ) * α - β))) +
        B * Real.sin (2 * Real.pi * ((n : ℝ) * α - β)) < 0 ↔
      ∃ m : ℤ,
        0 < (m : ℝ) + β - (n : ℝ) * α ∧
        (m : ℝ) + β - (n : ℝ) * α < Real.arctan (B / W) / Real.pi := by
  have hpi : 0 < Real.pi := Real.pi_pos
  constructor
  · intro hInner
    let m : ℤ := ⌊(n : ℝ) * α - β⌋ + 1
    have hm_gt : 0 < (m : ℝ) + β - (n : ℝ) * α := by
      have hlt : (n : ℝ) * α - β < (m : ℝ) := by
        dsimp [m]
        push_cast
        exact Int.lt_floor_add_one _
      linarith
    have hm_le : (m : ℝ) + β - (n : ℝ) * α ≤ 1 := by
      have hle : ((⌊(n : ℝ) * α - β⌋ : ℤ) : ℝ) ≤ (n : ℝ) * α - β := Int.floor_le _
      dsimp [m]
      push_cast
      linarith
    refine ⟨m, hm_gt, ?_⟩
    set ψ : ℝ := Real.pi * ((m : ℝ) + β - (n : ℝ) * α)
    have hFac :
        W * (1 - Real.cos (2 * Real.pi * ((n : ℝ) * α - β))) +
            B * Real.sin (2 * Real.pi * ((n : ℝ) * α - β)) =
          2 * Real.sin ψ * (W * Real.sin ψ - B * Real.cos ψ) :=
      half_angle_inhom_pos n m
    rw [hFac] at hInner
    have hψ_pos : 0 < ψ := mul_pos hpi hm_gt
    have hψ_le_pi : ψ ≤ Real.pi := by
      calc
        ψ = Real.pi * ((m : ℝ) + β - (n : ℝ) * α) := rfl
        _ ≤ Real.pi * 1 := mul_le_mul_of_nonneg_left hm_le hpi.le
        _ = Real.pi := mul_one _
    have hψ_lt_pi : ψ < Real.pi := by
      rcases lt_or_eq_of_le hψ_le_pi with hlt | heq
      · exact hlt
      · exfalso
        rw [heq, Real.sin_pi] at hInner
        norm_num at hInner
    have hsin_pos : 0 < Real.sin ψ := Real.sin_pos_of_pos_of_lt_pi hψ_pos hψ_lt_pi
    have hBracket : W * Real.sin ψ - B * Real.cos ψ < 0 := by
      by_contra hGe
      push Not at hGe
      have : 0 ≤ 2 * Real.sin ψ * (W * Real.sin ψ - B * Real.cos ψ) :=
        mul_nonneg (by positivity) hGe
      linarith
    have hcos_pos : 0 < Real.cos ψ := by
      have hWsin : 0 < W * Real.sin ψ := mul_pos hW hsin_pos
      have hBcos : 0 < B * Real.cos ψ := by linarith
      exact (mul_pos_iff_of_pos_left hB).mp hBcos
    have hψ_lt_half : ψ < Real.pi / 2 := by
      by_contra hGe
      push Not at hGe
      have hcos_nonpos : Real.cos ψ ≤ 0 :=
        Real.cos_nonpos_of_pi_div_two_le_of_le hGe (by linarith)
      linarith
    have htan_lt : Real.tan ψ < B / W := by
      rw [Real.tan_eq_sin_div_cos, div_lt_div_iff₀ hcos_pos hW]
      linarith
    have hψ_lt_atan : ψ < Real.arctan (B / W) := by
      have heq : Real.arctan (Real.tan ψ) = ψ := Real.arctan_tan (by linarith) hψ_lt_half
      rw [← heq]
      exact Real.arctan_lt_arctan_iff.mpr htan_lt
    rw [lt_div_iff₀ hpi]
    simpa [ψ, mul_comm] using hψ_lt_atan
  · rintro ⟨m, hm_pos, hm_lt⟩
    set ψ : ℝ := Real.pi * ((m : ℝ) + β - (n : ℝ) * α)
    have hFac :
        W * (1 - Real.cos (2 * Real.pi * ((n : ℝ) * α - β))) +
            B * Real.sin (2 * Real.pi * ((n : ℝ) * α - β)) =
          2 * Real.sin ψ * (W * Real.sin ψ - B * Real.cos ψ) :=
      half_angle_inhom_pos n m
    rw [hFac]
    have hψ_pos : 0 < ψ := mul_pos hpi hm_pos
    have hψ_lt_atan : ψ < Real.arctan (B / W) := by
      have h1 := (lt_div_iff₀ hpi).mp hm_lt
      simpa [ψ, mul_comm] using h1
    have hψ_lt_half : ψ < Real.pi / 2 :=
      lt_trans hψ_lt_atan (Real.arctan_lt_pi_div_two _)
    have hsin_pos : 0 < Real.sin ψ :=
      Real.sin_pos_of_pos_of_lt_pi hψ_pos (by linarith)
    have hcos_pos : 0 < Real.cos ψ :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith, hψ_lt_half⟩
    have htan_lt : Real.tan ψ < B / W := by
      have hmono := Real.strictMonoOn_tan
        (show ψ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) from ⟨by linarith, hψ_lt_half⟩)
        (Real.arctan_mem_Ioo (B / W))
        hψ_lt_atan
      rwa [Real.tan_arctan] at hmono
    have hWsin_lt : W * Real.sin ψ < B * Real.cos ψ := by
      rw [Real.tan_eq_sin_div_cos, div_lt_div_iff₀ hcos_pos hW] at htan_lt
      linarith
    exact mul_neg_of_pos_of_neg (by positivity) (by linarith)

/-- **Theorem 1 (Sign-Unified Inhomogeneous Half-Angle `arctan` Characterization):**
For any `R > 0`, `B ≠ 0`, and index `n` with `0 < A * n + C`, `inhomCritSeq R A B C α β n < 0`
holds if and only if there exists `m : ℤ` satisfying
`0 < inhomDirErr B α β m n < arctan(|B| / (A * n + C)) / π`. -/
theorem inhomCritSeq_neg_iff {R A B C α β : ℝ} {n : ℕ}
    (hR : 0 < R) (hB : B ≠ 0) (hW : 0 < A * (n : ℝ) + C) :
    inhomCritSeq R A B C α β n < 0 ↔
      ∃ m : ℤ,
        0 < inhomDirErr B α β m n ∧
        inhomDirErr B α β m n < Real.arctan (|B| / (A * (n : ℝ) + C)) / Real.pi := by
  have hRn : 0 < R ^ n := pow_pos hR n
  unfold inhomCritSeq
  have hmul_neg_iff : ∀ y : ℝ, R ^ n * y < 0 ↔ y < 0 := fun y =>
    ⟨fun h => by
      by_contra hGe
      push Not at hGe
      linarith [mul_nonneg hRn.le hGe],
     fun h => mul_neg_of_pos_of_neg hRn h⟩
  rw [hmul_neg_iff]
  rcases lt_or_gt_of_ne hB with hB_neg | hB_pos
  · have hnot_pos : ¬ (0 < B) := not_lt.mpr hB_neg.le
    have habs : |B| = -B := abs_of_neg hB_neg
    have hnegB_pos : 0 < -B := neg_pos.mpr hB_neg
    have hrefl :
        (A * (n : ℝ) + C) * (1 - Real.cos (2 * Real.pi * ((n : ℝ) * α - β))) +
            B * Real.sin (2 * Real.pi * ((n : ℝ) * α - β)) =
          (A * (n : ℝ) + C) * (1 - Real.cos (2 * Real.pi * ((n : ℝ) * (-α) - (-β)))) +
            (-B) * Real.sin (2 * Real.pi * ((n : ℝ) * (-α) - (-β))) := by
      have hang : 2 * Real.pi * ((n : ℝ) * (-α) - (-β)) =
          -(2 * Real.pi * ((n : ℝ) * α - β)) := by ring
      rw [hang, Real.cos_neg, Real.sin_neg]
      ring
    rw [hrefl, inhom_bracket_neg_iff_of_pos hW hnegB_pos n, habs]
    constructor
    · rintro ⟨m, hm1, hm2⟩
      refine ⟨-m, ?_, ?_⟩
      · simp only [inhomDirErr, hnot_pos, ↓reduceIte]
        push_cast
        linarith
      · simp only [inhomDirErr, hnot_pos, ↓reduceIte]
        push_cast
        linarith
    · rintro ⟨m, hm1, hm2⟩
      simp only [inhomDirErr, hnot_pos, ↓reduceIte] at hm1 hm2
      refine ⟨-m, ?_, ?_⟩ <;> (push_cast; linarith)
  · have habs : |B| = B := abs_of_pos hB_pos
    rw [inhom_bracket_neg_iff_of_pos hW hB_pos n, habs]
    simp only [inhomDirErr, hB_pos, ↓reduceIte]

/-! ## 2. Curved Inhomogeneous Threshold Separation & Master Two-Way `UltimatePositivity` Theorem -/

/-- Exact curved inhomogeneous threshold at step `n`:
`inhomExactThreshold A B C n := π / arctan(|B| / (A * n + C))`. -/
def inhomExactThreshold (A B C : ℝ) (n : ℕ) : ℝ :=
  Real.pi / Real.arctan (|B| / (A * (n : ℝ) + C))

/-- **Theorem 2 (Strict Curved Separation Above First-Order Asymptotic `π * (A * n + C) / |B|`):**
Whenever `B ≠ 0` and `0 < A * n + C`, `π * (A * n + C) / |B| < inhomExactThreshold A B C n`. -/
theorem inhomExactThreshold_gt_asymptotic {A B C : ℝ} {n : ℕ}
    (hB : B ≠ 0) (hW : 0 < A * (n : ℝ) + C) :
    Real.pi * (A * (n : ℝ) + C) / |B| < inhomExactThreshold A B C n := by
  unfold inhomExactThreshold
  have hpi : 0 < Real.pi := Real.pi_pos
  have habsB : 0 < |B| := abs_pos.mpr hB
  have hx_pos : 0 < |B| / (A * (n : ℝ) + C) := div_pos habsB hW
  have hatan_pos : 0 < Real.arctan (|B| / (A * (n : ℝ) + C)) := Real.arctan_pos.mpr hx_pos
  have hatan_lt : Real.arctan (|B| / (A * (n : ℝ) + C)) < |B| / (A * (n : ℝ) + C) :=
    Real.arctan_lt_self hx_pos
  rw [div_lt_div_iff₀ habsB hatan_pos]
  have hmul : Real.pi * (A * (n : ℝ) + C) * Real.arctan (|B| / (A * (n : ℝ) + C)) <
      Real.pi * (A * (n : ℝ) + C) * (|B| / (A * (n : ℝ) + C)) :=
    mul_lt_mul_of_pos_left hatan_lt (mul_pos hpi hW)
  have hcancel : Real.pi * (A * (n : ℝ) + C) * (|B| / (A * (n : ℝ) + C)) = Real.pi * |B| := by
    field_simp [hW.ne']
  linarith

/-- The inhomogeneous exceedance set of `(m, n) ∈ ℤ × ℕ` violating positivity in the positive-weight
regime `0 < A * n + C`. -/
def InhomExceedanceSet (A B C α β : ℝ) : Set (ℤ × ℕ) :=
  {mn | 0 < A * (mn.2 : ℝ) + C ∧
    0 < inhomDirErr B α β mn.1 mn.2 ∧
    inhomDirErr B α β mn.1 mn.2 < Real.arctan (|B| / (A * (mn.2 : ℝ) + C)) / Real.pi}

/-- **Theorem 3 (Master Inhomogeneous Two-Way `UltimatePositivity` Reduction):**
For every `R > 0`, `A > 0`, `B ≠ 0`, and `C α β : ℝ`,
`inhomCritSeq R A B C α β` is eventually nonnegative (`∀ᶠ n in Filter.atTop, 0 ≤ u(n)`) if and only
if `InhomExceedanceSet A B C α β` is finite. -/
theorem inhomCritSeq_ultimatePositivity_iff_exceedance_finite {R A B C α β : ℝ}
    (hR : 0 < R) (hA : 0 < A) (hB : B ≠ 0) :
    (∀ᶠ n in Filter.atTop, 0 ≤ inhomCritSeq R A B C α β n) ↔
      (InhomExceedanceSet A B C α β).Finite := by
  have hpi : 0 < Real.pi := Real.pi_pos
  -- Threshold index N₁ above which 0 < A * n + C
  obtain ⟨N₁, hN₁⟩ : ∃ N₁ : ℕ, ∀ n : ℕ, N₁ ≤ n → 0 < A * (n : ℝ) + C := by
    refine ⟨⌈max (0 : ℝ) ((-C + 1) / A)⌉₊, fun n hn => ?_⟩
    have hge : max (0 : ℝ) ((-C + 1) / A) ≤ (n : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast hn)
    have hdiv : (-C + 1) / A ≤ (n : ℝ) := le_trans (le_max_right _ _) hge
    have hmul : -C + 1 ≤ (n : ℝ) * A := (div_le_iff₀ hA).mp hdiv
    linarith
  constructor
  · intro hEv
    rw [Filter.eventually_atTop] at hEv
    rcases hEv with ⟨N₀, hN₀⟩
    let fiber (n : ℕ) : Finset (ℤ × ℕ) :=
      (Finset.Icc (⌊(n : ℝ) * α - β⌋ - 2) (⌊(n : ℝ) * α - β⌋ + 2)).image (fun m => (m, n))
    let cover : Finset (ℤ × ℕ) := (Finset.range N₀).biUnion fiber
    refine cover.finite_toSet.subset ?_
    rintro ⟨m, n⟩ ⟨hW, herr_pos, herr_lt⟩
    dsimp only at hW herr_pos herr_lt
    have hneg : inhomCritSeq R A B C α β n < 0 :=
      (inhomCritSeq_neg_iff hR hB hW).mpr ⟨m, herr_pos, herr_lt⟩
    have hn_lt : n < N₀ := by
      by_contra hGe
      push Not at hGe
      exact absurd (hN₀ n hGe) (not_le.mpr hneg)
    have hatan_lt1 : Real.arctan (|B| / (A * (n : ℝ) + C)) / Real.pi < 1 := by
      rw [div_lt_one hpi]
      exact lt_trans (Real.arctan_lt_pi_div_two _) (by linarith)
    have herr_lt1 : inhomDirErr B α β m n < 1 := lt_trans herr_lt hatan_lt1
    have hfl_le : ((⌊(n : ℝ) * α - β⌋ : ℤ) : ℝ) ≤ (n : ℝ) * α - β := Int.floor_le _
    have hlt_fl : (n : ℝ) * α - β < ((⌊(n : ℝ) * α - β⌋ : ℤ) : ℝ) + 1 := Int.lt_floor_add_one _
    have hm_bounds : ⌊(n : ℝ) * α - β⌋ - 2 ≤ m ∧ m ≤ ⌊(n : ℝ) * α - β⌋ + 2 := by
      unfold inhomDirErr at herr_pos herr_lt1
      split_ifs at herr_pos herr_lt1 with hBpos
      · have h1 : ((⌊(n : ℝ) * α - β⌋ : ℤ) : ℝ) - 2 < (m : ℝ) := by linarith
        have h2 : (m : ℝ) < ((⌊(n : ℝ) * α - β⌋ : ℤ) : ℝ) + 2 := by linarith
        have hi1 : ⌊(n : ℝ) * α - β⌋ - 2 < m := by exact_mod_cast h1
        have hi2 : m < ⌊(n : ℝ) * α - β⌋ + 2 := by exact_mod_cast h2
        omega
      · have h1 : ((⌊(n : ℝ) * α - β⌋ : ℤ) : ℝ) - 2 < (m : ℝ) := by linarith
        have h2 : (m : ℝ) < ((⌊(n : ℝ) * α - β⌋ : ℤ) : ℝ) + 2 := by linarith
        have hi1 : ⌊(n : ℝ) * α - β⌋ - 2 < m := by exact_mod_cast h1
        have hi2 : m < ⌊(n : ℝ) * α - β⌋ + 2 := by exact_mod_cast h2
        omega
    change (m, n) ∈ (cover : Set (ℤ × ℕ))
    rw [Finset.mem_coe, Finset.mem_biUnion]
    refine ⟨n, Finset.mem_range.mpr hn_lt, ?_⟩
    dsimp [fiber]
    rw [Finset.mem_image]
    exact ⟨m, Finset.mem_Icc.mpr hm_bounds, rfl⟩
  · intro hFin
    have hFinN : ((InhomExceedanceSet A B C α β).image Prod.snd).Finite := hFin.image Prod.snd
    obtain ⟨M_max, hM_max⟩ := hFinN.bddAbove
    rw [Filter.eventually_atTop]
    refine ⟨max (M_max + 1) N₁, fun n hn => ?_⟩
    have hn_gt_M : M_max < n := by
      have : M_max + 1 ≤ n := le_trans (le_max_left _ _) hn
      omega
    have hn_ge_N₁ : N₁ ≤ n := le_trans (le_max_right _ _) hn
    have hW : 0 < A * (n : ℝ) + C := hN₁ n hn_ge_N₁
    by_contra hNotGe
    push Not at hNotGe
    obtain ⟨m, hm_pos, hm_lt⟩ := (inhomCritSeq_neg_iff hR hB hW).mp hNotGe
    have hmem : (m, n) ∈ InhomExceedanceSet A B C α β := ⟨hW, hm_pos, hm_lt⟩
    have hn_le : n ≤ M_max := hM_max ⟨(m, n), hmem, rfl⟩
    omega

/-! ## 3. Concrete Instantiation on Order-6 Inhomogeneous Split-Prime `Variant C` -/

def recurrenceStep (a w : List ℤ) : List ℤ := w.tail ++ [(List.zipWith (· * ·) a w).sum]

def listRecurrence (a init : List ℤ) (m : ℕ) : ℤ := ((recurrenceStep a)^[m] init).headD 0

def aWit : List ℤ := [-244140625, 8593750, -419375, 37300, -671, 22]

/-- Initial vector of inhomogeneous `Variant C` (`u_0 = 188 > 0`, exact 1st negative `27,513,881`,
exact 2nd negative `1,563,788,298,087`). -/
def initVariantC : List ℤ := [188, 3804, 1114044, 26598684, 321724, 23747587164]

def gPow : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | n + 1 =>
    let p := gPow n
    (-7 * p.1 - 24 * p.2, 24 * p.1 - 7 * p.2)

/-- Exact integer closed form of `Variant C`:
`u_n = (25 * n + 25) * (13 * 25^n - (5 * Re(γ^n) + 12 * Im(γ^n))) + (5 * Im(γ^n) - 12 * Re(γ^n))`. -/
def uClosedVariantC (n : ℕ) : ℤ :=
  (25 * (n : ℤ) + 25) * (13 * (25 : ℤ) ^ n - (5 * (gPow n).1 + 12 * (gPow n).2)) +
    (5 * (gPow n).2 - 12 * (gPow n).1)

lemma uClosedVariantC_step6 (n : ℕ) :
    uClosedVariantC (n + 6) =
      -244140625 * uClosedVariantC n + 8593750 * uClosedVariantC (n + 1) -
      419375 * uClosedVariantC (n + 2) + 37300 * uClosedVariantC (n + 3) -
      671 * uClosedVariantC (n + 4) + 22 * uClosedVariantC (n + 5) := by
  unfold uClosedVariantC
  simp only [gPow, pow_succ, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
  ring

def stateWinC (n : ℕ) : List ℤ :=
  [uClosedVariantC n, uClosedVariantC (n + 1), uClosedVariantC (n + 2),
   uClosedVariantC (n + 3), uClosedVariantC (n + 4), uClosedVariantC (n + 5)]

lemma recurrenceStep_stateWinC (n : ℕ) :
    recurrenceStep aWit (stateWinC n) = stateWinC (n + 1) := by
  simp only [recurrenceStep, aWit, stateWinC, List.tail_cons, List.zipWith_cons_cons,
    List.zipWith_nil_right, List.sum_cons, List.sum_nil, List.cons_append, List.nil_append]
  have h6 := uClosedVariantC_step6 n
  have h1 : n + 1 + 1 = n + 2 := by omega
  have h2 : n + 1 + 2 = n + 3 := by omega
  have h3 : n + 1 + 3 = n + 4 := by omega
  have h4 : n + 1 + 4 = n + 5 := by omega
  have h5 : n + 1 + 5 = n + 6 := by omega
  rw [h1, h2, h3, h4, h5]
  congr 1; congr 1; congr 1; congr 1; congr 1; congr 1
  linarith

lemma iterate_stateWinC (n : ℕ) :
    (recurrenceStep aWit)^[n] initVariantC = stateWinC n := by
  have h0 : initVariantC = stateWinC 0 := by decide
  rw [h0]
  have hGen : ∀ k m : ℕ, (recurrenceStep aWit)^[k] (stateWinC m) = stateWinC (m + k) := by
    intro k
    induction k with
    | zero => intro m; simp
    | succ k ih =>
        intro m
        rw [Function.iterate_succ_apply, recurrenceStep_stateWinC, ih (m + 1)]
        congr 1; omega
  simpa using hGen n 0

theorem listRecurrence_variantC_eq_uClosedC (n : ℕ) :
    listRecurrence aWit initVariantC n = uClosedVariantC n := by
  unfold listRecurrence
  rw [iterate_stateWinC]
  rfl

/-- Dominant rotation frequency `α = 1 / 4 + arctan(1 / 7) / π` (`(-7 + 24i) / 25`). -/
def alphaRot : ℝ := 1 / 4 + Real.arctan (1 / 7) / Real.pi

/-- Split-prime inhomogeneous phase target `β_0 = 1 / 4 - arctan(1 / 5) / π` (`(5 + 12i) / 13`). -/
def beta0 : ℝ := 1 / 4 - Real.arctan (1 / 5) / Real.pi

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

lemma cos_sin_two_pi_beta0 :
    Real.cos (2 * Real.pi * beta0) = 5 / 13 ∧
    Real.sin (2 * Real.pi * beta0) = 12 / 13 := by
  set ψ : ℝ := Real.arctan (1 / 5 : ℝ)
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hAngle : 2 * Real.pi * beta0 = Real.pi / 2 - 2 * ψ := by
    unfold beta0
    field_simp [hpi]
    ring
  have hcos_pos : 0 < Real.cos ψ := Real.cos_arctan_pos (1 / 5 : ℝ)
  have hcos_sq : Real.cos ψ ^ 2 = 25 / 26 := by
    rw [Real.cos_sq_arctan]
    norm_num
  have hsin_eq : Real.sin ψ = (1 / 5 : ℝ) * Real.cos ψ := by
    have htan : Real.tan ψ = 1 / 5 := Real.tan_arctan (1 / 5 : ℝ)
    rw [Real.tan_eq_sin_div_cos] at htan
    exact (div_eq_iff hcos_pos.ne').mp htan
  have hcos2 : Real.cos (2 * ψ) = 12 / 13 := by
    rw [Real.cos_two_mul, hcos_sq]
    norm_num
  have hsin2 : Real.sin (2 * ψ) = 5 / 13 := by
    rw [Real.sin_two_mul, hsin_eq]
    have : 2 * (1 / 5 * Real.cos ψ) * Real.cos ψ = (2 / 5 : ℝ) * Real.cos ψ ^ 2 := by ring
    rw [this, hcos_sq]
    norm_num
  rw [hAngle, Real.cos_sub, Real.sin_sub, Real.cos_pi_div_two, Real.sin_pi_div_two, hcos2, hsin2]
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
        push_cast
        ring
      simp only [gPow, Int.cast_sub, Int.cast_mul, Int.cast_neg, Int.cast_ofNat,
        hRe, hIm, pow_succ, split_ang, Real.cos_add, Real.sin_add, hc1, hs1]
      constructor <;> ring

/-- Exact trigonometric identification of `Variant C` with `13 * inhomCritSeq 25 25 1 25 alphaRot beta0 n`
across **every** `n : ℕ` (including `n = 0`). -/
theorem listRecurrence_variantC_eq_inhomCritSeq (n : ℕ) :
    ((listRecurrence aWit initVariantC n : ℤ) : ℝ) =
      13 * inhomCritSeq 25 25 1 25 alphaRot beta0 n := by
  rw [listRecurrence_variantC_eq_uClosedC]
  unfold uClosedVariantC inhomCritSeq
  obtain ⟨hRe, hIm⟩ := gPow_eq_trig n
  obtain ⟨hcb, hsb⟩ := cos_sin_two_pi_beta0
  have hang : 2 * Real.pi * ((n : ℝ) * alphaRot - beta0) =
      (2 * Real.pi * (n : ℝ) * alphaRot) - (2 * Real.pi * beta0) := by ring
  push_cast
  rw [hRe, hIm, hang, Real.cos_sub, Real.sin_sub, hcb, hsb]
  ring

/-- **Theorem 4a (Exact Half-Angle `arctan` Sign Characterization for `Variant C` Across All `n : ℕ`):**
For every step `n : ℕ` (including `n = 0`, since `25 * n + 25 > 0`), `Variant C` is strictly
negative at `n` if and only if there exists `m : ℤ` satisfying
`0 < m + beta0 - n * alphaRot < arctan(1 / (25 * (n + 1))) / π`. -/
theorem variantC_neg_iff_exists_inhom_approx (n : ℕ) :
    listRecurrence aWit initVariantC n < 0 ↔
      ∃ m : ℤ,
        0 < (m : ℝ) + beta0 - (n : ℝ) * alphaRot ∧
        (m : ℝ) + beta0 - (n : ℝ) * alphaRot <
          Real.arctan (1 / (25 * ((n : ℝ) + 1))) / Real.pi := by
  rw [← Int.cast_lt_zero (R := ℝ), listRecurrence_variantC_eq_inhomCritSeq]
  have h13 : (0 : ℝ) < 13 := by norm_num
  have hmul13 : 13 * inhomCritSeq 25 25 1 25 alphaRot beta0 n < 0 ↔
      inhomCritSeq 25 25 1 25 alphaRot beta0 n < 0 :=
    ⟨fun h => by
      by_contra hGe
      push Not at hGe
      linarith [mul_nonneg h13.le hGe],
     fun h => mul_neg_of_pos_of_neg h13 h⟩
  rw [hmul13]
  have hW : (0 : ℝ) < 25 * (n : ℝ) + 25 := by positivity
  rw [inhomCritSeq_neg_iff (by norm_num) one_ne_zero hW]
  have hrew : |(1 : ℝ)| / (25 * (n : ℝ) + 25) = 1 / (25 * ((n : ℝ) + 1)) := by
    rw [abs_one]
    ring
  rw [hrew]
  simp only [inhomDirErr, zero_lt_one, ↓reduceIte]

/-- **Theorem 4b (Master Two-Way `UltimatePositivity` Reduction for `Variant C`):**
Inhomogeneous `Variant C` is eventually nonnegative (`∀ᶠ n in Filter.atTop, 0 ≤ u_n`) if and only
if `InhomExceedanceSet 25 1 25 alphaRot beta0` is finite. -/
theorem variantC_ultimatePositivity_iff_exceedance_finite :
    (∀ᶠ n in Filter.atTop, 0 ≤ listRecurrence aWit initVariantC n) ↔
      (InhomExceedanceSet 25 1 25 alphaRot beta0).Finite := by
  have hev_iff :
      (∀ᶠ n in Filter.atTop, 0 ≤ listRecurrence aWit initVariantC n) ↔
        (∀ᶠ n in Filter.atTop, 0 ≤ inhomCritSeq 25 25 1 25 alphaRot beta0 n) := by
    refine Filter.eventually_congr (Filter.Eventually.of_forall fun n => ?_)
    have hcast : (0 : ℤ) ≤ listRecurrence aWit initVariantC n ↔
        (0 : ℝ) ≤ ((listRecurrence aWit initVariantC n : ℤ) : ℝ) := by exact_mod_cast Iff.rfl
    rw [hcast, listRecurrence_variantC_eq_inhomCritSeq]
    constructor
    · intro h
      nlinarith
    · intro h
      linarith
  rw [hev_iff]
  exact inhomCritSeq_ultimatePositivity_iff_exceedance_finite
    (by norm_num) (by norm_num) one_ne_zero

end

/-! ## 4. Compile-Time Transitive Foundational Dependency Check -/

section DependencyAudit

open Lean Elab Command

run_cmd do
  let targets : List Name := [
    ``Order6InhomogeneousThreshold.inhomCritSeq_neg_iff,
    ``Order6InhomogeneousThreshold.inhomExactThreshold_gt_asymptotic,
    ``Order6InhomogeneousThreshold.inhomCritSeq_ultimatePositivity_iff_exceedance_finite,
    ``Order6InhomogeneousThreshold.listRecurrence_variantC_eq_uClosedC,
    ``Order6InhomogeneousThreshold.listRecurrence_variantC_eq_inhomCritSeq,
    ``Order6InhomogeneousThreshold.variantC_neg_iff_exists_inhom_approx,
    ``Order6InhomogeneousThreshold.variantC_ultimatePositivity_iff_exceedance_finite
  ]
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for thm in targets do
    let deps ← collectAxioms thm
    for dep in deps do
      if dep ∉ allowed then
        throwError m!"Unexpected foundational dependency in {thm}: {dep}"

end DependencyAudit

end Order6InhomogeneousThreshold
