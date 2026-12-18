import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.MetricSpace.Basic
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
# Baker-Free Two-Gap Directed-Margin Theorem & `|B| > π * A` Positivity Failure
(`Order6CriticalThresholdPi.lean`)

Formalized in Lean `v4.36.0` against Mathlib (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`) with
zero `sorry`, zero `native_decide`, and standard foundational dependencies
`{propext, Classical.choice, Quot.sound}`:

1. **Two-Gap Circle-Predecessor Lemma (`two_gap_circle_predecessor`):**
   Via an elementary two-turn Stern–Brocot convergent generator (`sbTurn`), for every irrational
   `α : ℝ` and every target `γ : ℝ`, arbitrarily large denominators `(r, q)` (`1 ≤ r < q`) yield an
   orbit index `i < q + r` and integer `m : ℤ` with
   `0 < γ - i * α - m < 1 / q` and `i * (γ - i * α - m) < 1`.
2. **Shifted-Predecessor Two-Sided Directed-Margin Lemma
   (`exists_unbounded_two_sided_directed_hits`):**
   Applying the two-gap predecessor to the shifted target `β - h * α - η / q` (`h = ⌊η * q⌋₊ + 1`)
   yields arbitrarily large `n ≥ N` and `m : ℤ` satisfying **both** a strict positive lower margin
   and a `(1 + ε)` upper bound:
   `η ^ 2 < n * (β - n * α - m) < 1 + ε`.
   Keeping `n * δ_n > η ^ 2 > 0` prevents exponentially tiny hits (`δ_n ≪ s^n`), eliminating any
   need for Baker's linear forms in logarithms when subdominant roots are present.
3. **Baker-Free `|B| > π * A ⟹ ¬ UltimatePositivity` with Arbitrary `o(1 / n)` Subdominant Tail
   (`infinite_negatives_of_gt_pi_mul_with_subdominant_tail` &
   `not_eventually_nonneg_of_gt_pi_mul_with_subdominant_tail`):**
   Whenever `‖l‖ = 1` (`l` non-torsion), `‖z‖ = 1`, `R > 0`, `A > 0`, **`π * A < |B|`**, and
   `n * E(n) → 0` as `n → ∞` (covering every subdominant exponential-polynomial remainder
   `O(n^d * (|ρ| / R)^n)` at Order `≥ 6` and arbitrary algebraic or transcendental phase `z`),
   `u(n) = R^n * (((A * n + C) * (1 - Re(l^n / z)) + B * Im(l^n / z)) + E(n))` is strictly
   negative infinitely often (`∀ N, ∃ n ≥ N, u(n) < 0`), closing the `(π, 7)` gap below
   `SkolemPositivity.IsCriticalClass 7` whenever `|B| > π * A`.
-/

namespace Order6CriticalThresholdPi

noncomputable section

open Real Complex Filter Topology

/-! ## 1. Elementary Two-Turn Stern–Brocot Convergent Generator -/

/-- A Farey / Stern–Brocot bracket `(a / r, b / q)` strictly straddling `α` with unit determinant
`r * b - q * a = 1`. -/
structure SBPair (α : ℝ) where
  a : ℤ
  b : ℤ
  r : ℕ
  q : ℕ
  hr : 1 ≤ r
  hq : 1 ≤ q
  hdet : (r : ℤ) * b - (q : ℤ) * a = 1
  hdr : 0 < (r : ℝ) * α - (a : ℝ)
  hdq : 0 < (b : ℝ) - (q : ℝ) * α

lemma irrat_lin_ne_zero {α : ℝ} (hα : Irrational α) {s : ℕ} (hs : 1 ≤ s) (c : ℤ) :
    (s : ℝ) * α - (c : ℝ) ≠ 0 := by
  intro hEq
  have hs_ne : ((s : ℤ) : ℝ) ≠ 0 := by exact_mod_cast (show s ≠ 0 by omega)
  have hrat : α = (c : ℝ) / ((s : ℤ) : ℝ) := by
    rw [eq_div_iff hs_ne]
    have : (s : ℝ) * α = (c : ℝ) := sub_eq_zero.mp hEq
    push_cast
    linarith
  exact hα.ne_rational c (s : ℤ) hrat

/-- Initial unit-determinant bracket `(⌊α⌋ / 1, (⌊α⌋ + 1) / 1)` around irrational `α`. -/
def sbInit (α : ℝ) (hα : Irrational α) : SBPair α where
  a := ⌊α⌋
  b := ⌊α⌋ + 1
  r := 1
  q := 1
  hr := le_rfl
  hq := le_rfl
  hdet := by omega
  hdr := by
    have hle : ((⌊α⌋ : ℤ) : ℝ) ≤ α := Int.floor_le α
    have hne : (1 : ℝ) * α - ((⌊α⌋ : ℤ) : ℝ) ≠ 0 :=
      irrat_lin_ne_zero hα le_rfl ⌊α⌋
    have hsub : 0 ≤ (1 : ℝ) * α - ((⌊α⌋ : ℤ) : ℝ) := by linarith
    exact lt_of_le_of_ne hsub hne.symm
  hdq := by
    have hlt : α < ((⌊α⌋ : ℤ) : ℝ) + 1 := Int.lt_floor_add_one α
    push_cast
    linarith

/-- Good convergent bracket with `r < q` and `0 < dq < dr` (so `dr < 1 / q` and `dq < 1 / (q + r)`). -/
structure GoodSBPair (α : ℝ) extends SBPair α where
  hr_lt_q : r < q
  hdq_lt_dr : (b : ℝ) - (q : ℝ) * α < (r : ℝ) * α - (a : ℝ)

/-- Two-turn Euclidean / Stern–Brocot step advancing `q` strictly and enforcing `r' < q'` and
`0 < dq' < dr'`. -/
def sbTurn {α : ℝ} (hα : Irrational α) (p : SBPair α) : GoodSBPair α :=
  let dr : ℝ := (p.r : ℝ) * α - (p.a : ℝ)
  let dq : ℝ := (p.b : ℝ) - (p.q : ℝ) * α
  let m₁ : ℕ := ⌊dr / dq⌋₊
  let a₁ : ℤ := p.a + (m₁ : ℤ) * p.b
  let r₁ : ℕ := p.r + m₁ * p.q
  have hr₁ : 1 ≤ r₁ := by have := p.hr; omega
  have hdr₁_eq : (r₁ : ℝ) * α - (a₁ : ℝ) = dr - (m₁ : ℝ) * dq := by
    dsimp [r₁, a₁, dr, dq]; push_cast; ring
  have hdr₁_pos : 0 < (r₁ : ℝ) * α - (a₁ : ℝ) := by
    have hle : (m₁ : ℝ) ≤ dr / dq := Nat.floor_le (div_nonneg p.hdr.le p.hdq.le)
    have hmul : (m₁ : ℝ) * dq ≤ dr := (le_div_iff₀ p.hdq).mp hle
    have hnonneg : 0 ≤ (r₁ : ℝ) * α - (a₁ : ℝ) := by rw [hdr₁_eq]; linarith
    have hne : (r₁ : ℝ) * α - (a₁ : ℝ) ≠ 0 := irrat_lin_ne_zero hα hr₁ a₁
    exact lt_of_le_of_ne hnonneg hne.symm
  have hdr₁_lt : (r₁ : ℝ) * α - (a₁ : ℝ) < dq := by
    have hlt : dr / dq < (m₁ : ℝ) + 1 := by
      simpa [m₁] using Nat.lt_floor_add_one (dr / dq)
    have hmul : dr < ((m₁ : ℝ) + 1) * dq := (div_lt_iff₀ p.hdq).mp hlt
    rw [hdr₁_eq]; linarith
  let dr₁ : ℝ := (r₁ : ℝ) * α - (a₁ : ℝ)
  let m₂ : ℕ := ⌊dq / dr₁⌋₊
  have hm₂ : 1 ≤ m₂ := by
    have h1 : (1 : ℝ) ≤ dq / dr₁ := (one_le_div hdr₁_pos).mpr hdr₁_lt.le
    exact Nat.le_floor h1
  let b₂ : ℤ := p.b + (m₂ : ℤ) * a₁
  let q₂ : ℕ := p.q + m₂ * r₁
  have hq₂ : 1 ≤ q₂ := by have := p.hq; omega
  have hr₁_lt_q₂ : r₁ < q₂ := by
    have hmr : 1 * r₁ ≤ m₂ * r₁ := Nat.mul_le_mul_right r₁ hm₂
    have hqp : 1 ≤ p.q := p.hq
    dsimp [q₂]; omega
  have hdq₂_eq : (b₂ : ℝ) - (q₂ : ℝ) * α = dq - (m₂ : ℝ) * dr₁ := by
    dsimp [b₂, q₂, dr₁, dq]; push_cast; ring
  have hdq₂_pos : 0 < (b₂ : ℝ) - (q₂ : ℝ) * α := by
    have hle : (m₂ : ℝ) ≤ dq / dr₁ := Nat.floor_le (div_nonneg p.hdq.le hdr₁_pos.le)
    have hmul : (m₂ : ℝ) * dr₁ ≤ dq := (le_div_iff₀ hdr₁_pos).mp hle
    have hnonneg : 0 ≤ (b₂ : ℝ) - (q₂ : ℝ) * α := by rw [hdq₂_eq]; linarith
    have hne : (q₂ : ℝ) * α - (b₂ : ℝ) ≠ 0 := irrat_lin_ne_zero hα hq₂ b₂
    have hne' : (b₂ : ℝ) - (q₂ : ℝ) * α ≠ 0 := by intro h0; apply hne; linarith
    exact lt_of_le_of_ne hnonneg hne'.symm
  have hdq₂_lt : (b₂ : ℝ) - (q₂ : ℝ) * α < dr₁ := by
    have hlt : dq / dr₁ < (m₂ : ℝ) + 1 := by
      simpa [m₂] using Nat.lt_floor_add_one (dq / dr₁)
    have hmul : dq < ((m₂ : ℝ) + 1) * dr₁ := (div_lt_iff₀ hdr₁_pos).mp hlt
    rw [hdq₂_eq]; linarith
  have hdet₂ : (r₁ : ℤ) * b₂ - (q₂ : ℤ) * a₁ = 1 := by
    have hd0 := p.hdet
    dsimp [r₁, a₁, b₂, q₂]
    linear_combination hd0
  { a := a₁
    b := b₂
    r := r₁
    q := q₂
    hr := hr₁
    hq := hq₂
    hdet := hdet₂
    hdr := hdr₁_pos
    hdq := hdq₂_pos
    hr_lt_q := hr₁_lt_q₂
    hdq_lt_dr := hdq₂_lt }

lemma sbTurn_q_gt {α : ℝ} (hα : Irrational α) (p : SBPair α) :
    p.q + 1 ≤ (sbTurn hα p).q := by
  dsimp [sbTurn]
  set dr : ℝ := (p.r : ℝ) * α - (p.a : ℝ)
  set dq : ℝ := (p.b : ℝ) - (p.q : ℝ) * α
  set m₁ : ℕ := ⌊dr / dq⌋₊
  set a₁ : ℤ := p.a + (m₁ : ℤ) * p.b
  set r₁ : ℕ := p.r + m₁ * p.q
  have hr₁ : 1 ≤ r₁ := by have := p.hr; omega
  set dr₁ : ℝ := (r₁ : ℝ) * α - (a₁ : ℝ)
  have hdr₁_eq : dr₁ = dr - (m₁ : ℝ) * dq := by
    dsimp [dr₁, r₁, a₁, dr, dq]; push_cast; ring
  have hdr₁_pos : 0 < dr₁ := by
    have hle : (m₁ : ℝ) ≤ dr / dq := Nat.floor_le (div_nonneg p.hdr.le p.hdq.le)
    have hmul : (m₁ : ℝ) * dq ≤ dr := (le_div_iff₀ p.hdq).mp hle
    have hne : (r₁ : ℝ) * α - (a₁ : ℝ) ≠ 0 := irrat_lin_ne_zero hα hr₁ a₁
    exact lt_of_le_of_ne (by linarith) hne.symm
  have hdr₁_lt : dr₁ < dq := by
    have hlt : dr / dq < (m₁ : ℝ) + 1 := Nat.lt_floor_add_one (dr / dq)
    have hmul : dr < ((m₁ : ℝ) + 1) * dq := (div_lt_iff₀ p.hdq).mp hlt
    linarith
  have hm₂ : 1 ≤ ⌊dq / dr₁⌋₊ :=
    Nat.le_floor ((one_le_div hdr₁_pos).mpr hdr₁_lt.le)
  have hprod : 1 ≤ ⌊dq / dr₁⌋₊ * r₁ := Nat.mul_le_mul hm₂ hr₁
  omega

/-- Produces a `GoodSBPair α` with `Q + 1 ≤ q` for any requested threshold `Q : ℕ`. -/
lemma exists_good_sbPair {α : ℝ} (hα : Irrational α) (Q : ℕ) :
    ∃ g : GoodSBPair α, Q + 1 ≤ g.q := by
  induction Q with
  | zero =>
      refine ⟨sbTurn hα (sbInit α hα), ?_⟩
      exact (sbInit α hα).hq.trans (by have := sbTurn_q_gt hα (sbInit α hα); omega)
  | succ Q ih =>
      rcases ih with ⟨g, hg⟩
      refine ⟨sbTurn hα g.toSBPair, ?_⟩
      have hgt := sbTurn_q_gt hα g.toSBPair
      omega

lemma goodSBPair_gap_bounds {α : ℝ} (g : GoodSBPair α) :
    let dr := (g.r : ℝ) * α - (g.a : ℝ)
    let dq := (g.b : ℝ) - (g.q : ℝ) * α
    (g.q : ℝ) * dr + (g.r : ℝ) * dq = 1 ∧
    dr < 1 / (g.q : ℝ) ∧
    dq < 1 / ((g.q + g.r : ℕ) : ℝ) := by
  intro dr dq
  have hdet_real : ((g.r : ℤ) : ℝ) * (g.b : ℝ) - ((g.q : ℤ) : ℝ) * (g.a : ℝ) = 1 := by
    exact_mod_cast g.hdet
  have hsum : (g.q : ℝ) * dr + (g.r : ℝ) * dq = 1 := by
    dsimp [dr, dq]; push_cast at hdet_real ⊢; linarith
  have hq_pos : (0 : ℝ) < (g.q : ℝ) := Nat.cast_pos.mpr (by have := g.hq; omega)
  have hr_pos : (0 : ℝ) < (g.r : ℝ) := Nat.cast_pos.mpr (by have := g.hr; omega)
  have hqr_pos : (0 : ℝ) < ((g.q + g.r : ℕ) : ℝ) := by push_cast; linarith
  refine ⟨hsum, ?_, ?_⟩
  · rw [lt_div_iff₀ hq_pos]
    have : 0 < (g.r : ℝ) * dq := mul_pos hr_pos g.hdq
    linarith
  · rw [lt_div_iff₀ hqr_pos]
    have hlt : (g.q : ℝ) * dq < (g.q : ℝ) * dr := mul_lt_mul_of_pos_left g.hdq_lt_dr hq_pos
    push_cast
    linarith

/-! ## 2. Single-Cycle Circle Partition & Two-Gap Predecessor Lemma -/

private lemma exists_interval_crossing {t : ℝ} (f : ℕ → ℝ) :
    ∀ {M : ℕ}, f 0 < t → t ≤ f M → ∃ k < M, f k < t ∧ t ≤ f (k + 1)
  | 0, hf0, hfM => absurd (lt_of_lt_of_le hf0 hfM) (lt_irrefl (f 0))
  | M + 1, hf0, hfM1 => by
      rcases le_or_gt t (f M) with hle | hgt
      · obtain ⟨k, hk, h1, h2⟩ := exists_interval_crossing f hf0 hle
        exact ⟨k, Nat.lt_succ_of_lt hk, h1, h2⟩
      · exact ⟨M, Nat.lt_succ_self M, hgt, hfM1⟩

/-- **Theorem 1 (Two-Gap Circle-Predecessor Lemma):**
For every `GoodSBPair α` and every real target `γ : ℝ`, there exist an orbit index
`i < g.q + g.r` and an integer `m : ℤ` such that the directed error `e = γ - i * α - m` satisfies
`0 < e`, `e < 1 / g.q`, and `i * e < 1`. -/
theorem two_gap_circle_predecessor {α : ℝ} (g : GoodSBPair α) (γ : ℝ) :
    ∃ (i : ℕ) (m : ℤ),
      i < g.q + g.r ∧
      0 < γ - (i : ℝ) * α - (m : ℝ) ∧
      γ - (i : ℝ) * α - (m : ℝ) < 1 / (g.q : ℝ) ∧
      (i : ℝ) * (γ - (i : ℝ) * α - (m : ℝ)) < 1 := by
  let M : ℕ := g.q + g.r
  have hM_pos : 0 < M := by have := g.hq; omega
  let dr : ℝ := (g.r : ℝ) * α - (g.a : ℝ)
  let dq : ℝ := (g.b : ℝ) - (g.q : ℝ) * α
  obtain ⟨hsum1, hdr_bound, hdq_bound⟩ := goodSBPair_gap_bounds g
  let orbIdx (k : ℕ) : ℕ := (k * g.r) % M
  let stepLen (i : ℕ) : ℝ := if i < g.q then dr else dq
  let yPos (n : ℕ) : ℝ := ∑ k ∈ Finset.range n, stepLen (orbIdx k)
  -- 1. Modulo-1 orbit invariant: `yPos k = orbIdx k * α - c_k`
  have hy_mod : ∀ k : ℕ, ∃ c : ℤ, yPos k = (orbIdx k : ℝ) * α - (c : ℝ) := by
    intro k
    induction k with
    | zero =>
        refine ⟨0, ?_⟩
        simp [yPos, orbIdx]
    | succ k ih =>
        rcases ih with ⟨c, hc⟩
        have hy_succ : yPos (k + 1) = yPos k + stepLen (orbIdx k) :=
          Finset.sum_range_succ (fun j => stepLen (orbIdx j)) k
        have hi_lt : orbIdx k < M := Nat.mod_lt _ hM_pos
        have hnext_mod : orbIdx (k + 1) = (orbIdx k + g.r) % M := by
          dsimp [orbIdx]
          rw [Nat.succ_mul, Nat.mod_add_mod]
        by_cases hiq : orbIdx k < g.q
        · have hlt_M : orbIdx k + g.r < M := by dsimp [M]; omega
          have hnext : orbIdx (k + 1) = orbIdx k + g.r := by
            rw [hnext_mod, Nat.mod_eq_of_lt hlt_M]
          refine ⟨c + g.a, ?_⟩
          rw [hy_succ, hc, hnext]
          simp only [stepLen, hiq, ↓reduceIte]
          dsimp [dr]; push_cast; ring
        · have hge_q : g.q ≤ orbIdx k := Nat.le_of_not_lt hiq
          have hsub_lt : orbIdx k - g.q < M := by dsimp [M] at hi_lt ⊢; omega
          have hadd_eq : orbIdx k + g.r = (orbIdx k - g.q) + M := by dsimp [M]; omega
          have hnext : orbIdx (k + 1) = orbIdx k - g.q := by
            rw [hnext_mod, hadd_eq, Nat.add_mod_right, Nat.mod_eq_of_lt hsub_lt]
          refine ⟨c - g.b, ?_⟩
          rw [hy_succ, hc, hnext]
          simp only [stepLen, hiq, ↓reduceIte]
          have hcast_sub : ((orbIdx k - g.q : ℕ) : ℝ) = (orbIdx k : ℝ) - (g.q : ℝ) :=
            Nat.cast_sub hge_q
          rw [hcast_sub]
          dsimp [dq]; push_cast; ring
  -- 2. Bijection `orbIdx : range M → range M` via Bezout inverse `r * (b + a) - M * a = 1`
  have horb_inj : ∀ k₁ ∈ Finset.range M, ∀ k₂ ∈ Finset.range M,
      orbIdx k₁ = orbIdx k₂ → k₁ = k₂ := by
    intro k₁ hk₁ k₂ hk₂ hEq
    rw [Finset.mem_range] at hk₁ hk₂
    have hmod_int : ((k₁ : ℤ) * (g.r : ℤ)) % (M : ℤ) = ((k₂ : ℤ) * (g.r : ℤ)) % (M : ℤ) := by
      exact_mod_cast hEq
    have hdvd_prod : (M : ℤ) ∣ ((k₁ : ℤ) - (k₂ : ℤ)) * (g.r : ℤ) := by
      have hsub_mod := Int.ModEq.sub_right ((k₂ : ℤ) * (g.r : ℤ)) (show Int.ModEq (M : ℤ) ((k₁ : ℤ) * (g.r : ℤ)) ((k₂ : ℤ) * (g.r : ℤ)) from hmod_int)
      rw [sub_self] at hsub_mod
      have hdvd0 : (M : ℤ) ∣ (k₁ : ℤ) * (g.r : ℤ) - (k₂ : ℤ) * (g.r : ℤ) :=
        Int.modEq_zero_iff_dvd.mp hsub_mod
      simpa [sub_mul] using hdvd0
    rcases hdvd_prod with ⟨w, hw⟩
    have hbez : (g.r : ℤ) * (g.b + g.a) - (M : ℤ) * g.a = 1 := by
      have hd0 := g.hdet
      dsimp [M]; linear_combination hd0
    have hdiff_dvd : (k₁ : ℤ) - (k₂ : ℤ) = (M : ℤ) * (w * (g.b + g.a) - ((k₁ : ℤ) - (k₂ : ℤ)) * g.a) := by
      linear_combination ((k₁ : ℤ) - (k₂ : ℤ)) * (-hbez) + (g.b + g.a) * hw
    rcases exists_eq_mul_right_of_dvd ⟨w * (g.b + g.a) - ((k₁ : ℤ) - (k₂ : ℤ)) * g.a, hdiff_dvd⟩ with ⟨z, hz⟩
    by_cases hz0 : z = 0
    · rw [hz0, mul_zero] at hz
      omega
    · exfalso
      rcases lt_or_gt_of_ne hz0 with hneg | hpos
      · have : (M : ℤ) * z ≤ (M : ℤ) * (-1) :=
          mul_le_mul_of_nonneg_left (by omega) (by positivity)
        omega
      · have : (M : ℤ) * 1 ≤ (M : ℤ) * z :=
          mul_le_mul_of_nonneg_left (by omega) (by positivity)
        omega
  have hy_M : yPos M = 1 := by
    have himg : Finset.image orbIdx (Finset.range M) = Finset.range M := by
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        rw [Finset.mem_image] at hx
        rcases hx with ⟨k, _, rfl⟩
        exact Finset.mem_range.mpr (Nat.mod_lt _ hM_pos)
      · rw [Finset.card_image_of_injOn (fun a ha b hb h => horb_inj a ha b hb h)]
    have hsum_eq : yPos M = ∑ i ∈ Finset.range M, stepLen i := by
      calc yPos M = ∑ k ∈ Finset.range M, stepLen (orbIdx k) := rfl
        _ = ∑ i ∈ Finset.image orbIdx (Finset.range M), stepLen i :=
            (Finset.sum_image (fun a ha b hb h => horb_inj a ha b hb h)).symm
        _ = ∑ i ∈ Finset.range M, stepLen i := by rw [himg]
    rw [hsum_eq]
    dsimp [M]
    rw [Finset.sum_range_add stepLen g.q g.r]
    have h1 : ∑ x ∈ Finset.range g.q, stepLen x = (g.q : ℝ) * dr := by
      have : ∀ x ∈ Finset.range g.q, stepLen x = dr := by
        intro x hx; rw [Finset.mem_range] at hx; simp [stepLen, hx]
      rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have h2 : ∑ x ∈ Finset.range g.r, stepLen (g.q + x) = (g.r : ℝ) * dq := by
      have : ∀ x ∈ Finset.range g.r, stepLen (g.q + x) = dq := by
        intro x _; have hnot : ¬ (g.q + x < g.q) := by omega
        simp [stepLen, hnot]
      rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [h1, h2]
    exact hsum1
  -- 3. Locate `t = γ - (⌈γ⌉ - 1) ∈ (0, 1]` inside `(yPos k, yPos (k + 1)]`
  let p₀ : ℤ := ⌈γ⌉ - 1
  let t : ℝ := γ - (p₀ : ℝ)
  have ht_pos : 0 < t := by
    have hlt : ((⌈γ⌉ : ℤ) : ℝ) < γ + 1 := Int.ceil_lt_add_one γ
    dsimp [t, p₀]; push_cast; linarith
  have ht_le1 : t ≤ 1 := by
    have hle : γ ≤ ((⌈γ⌉ : ℤ) : ℝ) := Int.le_ceil γ
    dsimp [t, p₀]; push_cast; linarith
  have hy0 : yPos 0 < t := by simpa [yPos] using ht_pos
  have hyM : t ≤ yPos M := by rwa [hy_M]
  obtain ⟨k, hkM, hlow, hhigh⟩ := exists_interval_crossing yPos hy0 hyM
  obtain ⟨c, hc⟩ := hy_mod k
  let i : ℕ := orbIdx k
  have hi_lt : i < g.q + g.r := Nat.mod_lt _ hM_pos
  have hy_step : yPos (k + 1) = yPos k + stepLen i :=
    Finset.sum_range_succ (fun j => stepLen (orbIdx j)) k
  let m : ℤ := p₀ - c
  have herr_eq : γ - (i : ℝ) * α - (m : ℝ) = t - yPos k := by
    dsimp [t, m, i] at hc ⊢
    rw [hc]; push_cast; ring
  have herr_pos : 0 < γ - (i : ℝ) * α - (m : ℝ) := by rw [herr_eq]; linarith
  have herr_le_step : γ - (i : ℝ) * α - (m : ℝ) ≤ stepLen i := by
    rw [herr_eq]; linarith
  refine ⟨i, m, hi_lt, herr_pos, ?_, ?_⟩
  · by_cases hiq : i < g.q
    · have hst : stepLen i = dr := by simp [stepLen, hiq]
      linarith
    · have hst : stepLen i = dq := by simp [stepLen, hiq]
      have hdq_lt_dr : dq < dr := g.hdq_lt_dr
      linarith
  · by_cases hiq : i < g.q
    · have hst : stepLen i = dr := by simp [stepLen, hiq]
      have hi_le : (i : ℝ) ≤ (g.q : ℝ) := by exact_mod_cast hiq.le
      have hdr_pos : 0 < dr := g.hdr
      calc (i : ℝ) * (γ - (i : ℝ) * α - (m : ℝ))
          ≤ (i : ℝ) * dr := mul_le_mul_of_nonneg_left (by rwa [hst] at herr_le_step) (by positivity)
        _ ≤ (g.q : ℝ) * dr := mul_le_mul_of_nonneg_right hi_le hdr_pos.le
        _ < (g.q : ℝ) * (1 / (g.q : ℝ)) :=
            mul_lt_mul_of_pos_left hdr_bound (Nat.cast_pos.mpr (by have := g.hq; omega))
        _ = 1 := by
            have hq_ne : (g.q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := g.hq; omega)
            field_simp [hq_ne]
    · have hst : stepLen i = dq := by simp [stepLen, hiq]
      have hi_le : (i : ℝ) ≤ ((g.q + g.r : ℕ) : ℝ) := by exact_mod_cast hi_lt.le
      have hdq_pos : 0 < dq := g.hdq
      have hqr_pos : (0 : ℝ) < ((g.q + g.r : ℕ) : ℝ) := Nat.cast_pos.mpr hM_pos
      calc (i : ℝ) * (γ - (i : ℝ) * α - (m : ℝ))
          ≤ (i : ℝ) * dq := mul_le_mul_of_nonneg_left (by rwa [hst] at herr_le_step) (by positivity)
        _ ≤ ((g.q + g.r : ℕ) : ℝ) * dq := mul_le_mul_of_nonneg_right hi_le hdq_pos.le
        _ < ((g.q + g.r : ℕ) : ℝ) * (1 / ((g.q + g.r : ℕ) : ℝ)) :=
            mul_lt_mul_of_pos_left hdq_bound hqr_pos
        _ = 1 := by field_simp [hqr_pos.ne']

/-! ## 3. Shifted-Predecessor Two-Sided Directed-Margin Lemma -/

/-- **Theorem 2 (Shifted-Predecessor Two-Sided Directed-Margin Lemma):**
For every irrational `α : ℝ`, every phase `β : ℝ`, and every `ε > 0`, setting
`η = min (1 / 4) (ε / 5) > 0`, for every `N : ℕ` there exist `n ≥ N` (`1 ≤ n`) and `m : ℤ` such
that:
`η ^ 2 < n * (β - n * α - m) ∧ n * (β - n * α - m) < 1 + ε`. -/
theorem exists_unbounded_two_sided_directed_hits {α : ℝ} (hα : Irrational α) (β : ℝ)
    {ε : ℝ} (hε : 0 < ε) (N : ℕ) :
    let η : ℝ := min (1 / 4) (ε / 5)
    ∃ (n : ℕ) (m : ℤ),
      N ≤ n ∧ 1 ≤ n ∧
      η ^ 2 < (n : ℝ) * (β - (n : ℝ) * α - (m : ℝ)) ∧
      (n : ℝ) * (β - (n : ℝ) * α - (m : ℝ)) < 1 + ε := by
  intro η
  have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
  have hη_le_quarter : η ≤ 1 / 4 := min_le_left _ _
  have h5η_le_ε : 5 * η ≤ ε := by
    have : η ≤ ε / 5 := min_le_right _ _
    linarith
  let targetQ : ℝ := max ((N : ℝ) / η) (2 / η)
  let Q : ℕ := ⌊targetQ⌋₊ + 1
  obtain ⟨g, hgQ⟩ := exists_good_sbPair hα Q
  have hq_pos : (0 : ℝ) < (g.q : ℝ) := Nat.cast_pos.mpr (by have := g.hq; omega)
  have hQ_gt : targetQ < (g.q : ℝ) := by
    have h1 : targetQ < (Q : ℝ) := by
      dsimp [Q]; push_cast; exact Nat.lt_floor_add_one targetQ
    have h2 : (Q : ℝ) < (g.q : ℝ) := by exact_mod_cast (show Q < g.q by omega)
    exact lt_trans h1 h2
  have hN_lt_ηq : (N : ℝ) < η * (g.q : ℝ) := by
    have : (N : ℝ) / η < (g.q : ℝ) := lt_of_le_of_lt (le_max_left _ _) hQ_gt
    have hm := (div_lt_iff₀ hη_pos).mp this
    linarith
  have h2_div_q : 2 / (g.q : ℝ) < η := by
    have : 2 / η < (g.q : ℝ) := lt_of_le_of_lt (le_max_right _ _) hQ_gt
    have hm := (div_lt_iff₀ hη_pos).mp this
    rw [div_lt_iff₀ hq_pos]
    linarith
  let h : ℕ := ⌊η * (g.q : ℝ)⌋₊ + 1
  have hh_gt : η * (g.q : ℝ) < (h : ℝ) := by
    dsimp [h]; push_cast; exact Nat.lt_floor_add_one _
  have hh_le : (h : ℝ) ≤ η * (g.q : ℝ) + 1 := by
    have hfl : ((⌊η * (g.q : ℝ)⌋₊ : ℕ) : ℝ) ≤ η * (g.q : ℝ) :=
      Nat.floor_le (by positivity)
    dsimp [h]; push_cast; linarith
  have hN_le_h : N ≤ h := by
    have : (N : ℝ) < (h : ℝ) := lt_trans hN_lt_ηq hh_gt
    exact le_of_lt (by exact_mod_cast this)
  have hh1 : 1 ≤ h := by dsimp [h]; omega
  let γ : ℝ := β - (h : ℝ) * α - η / (g.q : ℝ)
  obtain ⟨i, m, hi_lt, he_pos, he_lt_invq, hie_lt1⟩ := two_gap_circle_predecessor g γ
  let n : ℕ := h + i
  have hN_le_n : N ≤ n := le_trans hN_le_h (Nat.le_add_right h i)
  have hn1 : 1 ≤ n := le_trans hh1 (Nat.le_add_right h i)
  let e : ℝ := γ - (i : ℝ) * α - (m : ℝ)
  have hδ_eq : β - (n : ℝ) * α - (m : ℝ) = e + η / (g.q : ℝ) := by
    dsimp [n, e, γ]; push_cast; ring
  have hn_gt_ηq : η * (g.q : ℝ) < (n : ℝ) := by
    have : (h : ℝ) ≤ (n : ℝ) := by dsimp [n]; push_cast; linarith
    linarith
  have hδ_gt : η / (g.q : ℝ) < e + η / (g.q : ℝ) := by linarith
  have hlow : η ^ 2 < (n : ℝ) * (β - (n : ℝ) * α - (m : ℝ)) := by
    rw [hδ_eq]
    have hprod : (η * (g.q : ℝ)) * (η / (g.q : ℝ)) < (n : ℝ) * (e + η / (g.q : ℝ)) :=
      mul_lt_mul hn_gt_ηq hδ_gt.le (by positivity) (by positivity)
    have hsimp : (η * (g.q : ℝ)) * (η / (g.q : ℝ)) = η ^ 2 := by
      field_simp [hq_pos.ne']
    linarith
  have hi_lt_2q : (i : ℝ) < 2 * (g.q : ℝ) := by
    have hrq : g.r < g.q := g.hr_lt_q
    have hilt : i < 2 * g.q := by omega
    exact_mod_cast hilt
  have hhe : (h : ℝ) * e < η + 1 / (g.q : ℝ) := by
    calc (h : ℝ) * e < (h : ℝ) * (1 / (g.q : ℝ)) :=
          mul_lt_mul_of_pos_left he_lt_invq (Nat.cast_pos.mpr (by omega))
      _ ≤ (η * (g.q : ℝ) + 1) * (1 / (g.q : ℝ)) :=
          mul_le_mul_of_nonneg_right hh_le (by positivity)
      _ = η + 1 / (g.q : ℝ) := by field_simp [hq_pos.ne']
  have hn_ηq : ((h + i : ℕ) : ℝ) * (η / (g.q : ℝ)) < 2 * η + η ^ 2 + η / (g.q : ℝ) := by
    have hsum_bound : ((h + i : ℕ) : ℝ) < (2 + η) * (g.q : ℝ) + 1 := by
      push_cast; linarith
    calc ((h + i : ℕ) : ℝ) * (η / (g.q : ℝ))
        < ((2 + η) * (g.q : ℝ) + 1) * (η / (g.q : ℝ)) :=
          mul_lt_mul_of_pos_right hsum_bound (by positivity)
      _ = 2 * η + η ^ 2 + η / (g.q : ℝ) := by field_simp [hq_pos.ne']
  have hhigh : (n : ℝ) * (β - (n : ℝ) * α - (m : ℝ)) < 1 + ε := by
    rw [hδ_eq]
    have hexp : (n : ℝ) * (e + η / (g.q : ℝ)) =
        (i : ℝ) * e + (h : ℝ) * e + ((h + i : ℕ) : ℝ) * (η / (g.q : ℝ)) := by
      dsimp [n]; push_cast; ring
    have h1q_plus : 1 / (g.q : ℝ) + η / (g.q : ℝ) < 2 / (g.q : ℝ) := by
      have : 1 + η < 2 := by linarith
      calc 1 / (g.q : ℝ) + η / (g.q : ℝ) = (1 + η) / (g.q : ℝ) := by ring
        _ < 2 / (g.q : ℝ) := div_lt_div_of_pos_right this hq_pos
    have hη2_lt : η ^ 2 ≤ η := by nlinarith
    rw [hexp]
    linarith
  exact ⟨n, m, hN_le_n, hn1, hlow, hhigh⟩

/-! ## 4. Baker-Free `|B| > π * A ⟹ ¬ UltimatePositivity` (With Arbitrary `o(1 / n)` Tail) -/

private lemma irrational_neg_of_irrational {α : ℝ} (hα : Irrational α) : Irrational (-α) := by
  rw [irrational_iff_ne_rational]
  intro a b hb hEq
  have hb_real : (b : ℝ) ≠ 0 := by exact_mod_cast hb
  have : α = ((-a : ℤ) : ℝ) / (b : ℝ) := by
    push_cast
    rw [eq_div_iff hb_real] at hEq ⊢
    linarith
  exact hα.ne_rational (-a) b this

private lemma unit_circle_nontorsion_param {l z : ℂ}
    (hl : ‖l‖ = 1) (hz : ‖z‖ = 1) (hnt : ∀ k : ℕ, 1 ≤ k → l ^ k ≠ 1) :
    ∃ α β : ℝ,
      Irrational α ∧
      ∀ n : ℕ,
        (l ^ n / z).re = Real.cos (2 * Real.pi * ((n : ℝ) * α - β)) ∧
        (l ^ n / z).im = Real.sin (2 * Real.pi * ((n : ℝ) * α - β)) := by
  obtain ⟨θl, hθl⟩ := (Complex.norm_eq_one_iff l).mp hl
  obtain ⟨θz, hθz⟩ := (Complex.norm_eq_one_iff z).mp hz
  have hpi : 0 < Real.pi := Real.pi_pos
  let α : ℝ := θl / (2 * Real.pi)
  let β : ℝ := θz / (2 * Real.pi)
  have hα_irrat : Irrational α := by
    rw [irrational_iff_ne_rational]
    intro a b hb hEq
    let k : ℕ := b.natAbs
    have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hb)
    have hbk : (b : ℤ) = (k : ℤ) ∨ (b : ℤ) = -(k : ℤ) := Int.natAbs_eq b
    have hexists_m : ∃ m : ℤ, (k : ℝ) * α = (m : ℝ) := by
      have hb_real : (b : ℝ) ≠ 0 := by exact_mod_cast hb
      have hmul : (b : ℝ) * α = (a : ℝ) := by
        rw [hEq, mul_div_cancel₀ _ hb_real]
      rcases hbk with hpos | hneg
      · refine ⟨a, ?_⟩
        have : (b : ℝ) = (k : ℝ) := by exact_mod_cast hpos
        rwa [← this]
      · refine ⟨-a, ?_⟩
        have hb_neg : (b : ℝ) = -(k : ℝ) := by exact_mod_cast hneg
        rw [hb_neg] at hmul
        push_cast
        linarith
    rcases hexists_m with ⟨m, hm⟩
    have hθk : ((k : ℝ) * θl : ℝ) = (m : ℝ) * (2 * Real.pi) := by
      have hθ_eq : θl = α * (2 * Real.pi) := by dsimp [α]; field_simp [hpi.ne']
      rw [hθ_eq, ← mul_assoc, hm]
    have hlk : l ^ k = 1 := by
      rw [← hθl, ← Complex.exp_nat_mul]
      have harg : (k : ℂ) * ((θl : ℂ) * Complex.I) = (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
        have hc : (((k : ℝ) * θl : ℝ) : ℂ) = (((m : ℝ) * (2 * Real.pi) : ℝ) : ℂ) :=
          congrArg Complex.ofReal hθk
        push_cast at hc
        linear_combination hc * Complex.I
      rw [harg]
      exact Complex.exp_int_mul_two_pi_mul_I m
    exact hnt k hk1 hlk
  refine ⟨α, β, hα_irrat, ?_⟩
  intro n
  have hθl_eq : θl = 2 * Real.pi * α := by dsimp [α]; field_simp [hpi.ne']
  have hθz_eq : θz = 2 * Real.pi * β := by dsimp [β]; field_simp [hpi.ne']
  have hexp : l ^ n / z =
      Complex.exp (((2 * Real.pi * ((n : ℝ) * α - β) : ℝ) : ℂ) * Complex.I) := by
    rw [← hθl, ← hθz, ← Complex.exp_nat_mul, ← Complex.exp_sub]
    congr 1
    rw [hθl_eq, hθz_eq]
    push_cast
    ring
  rw [hexp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  exact ⟨rfl, rfl⟩

/-- **Theorem 3 (Baker-Free `|B| > π * A` Infinite Negativity Theorem with `o(1 / n)` Tail):**
Let `‖l‖ = 1` (`l` non-torsion) and `‖z‖ = 1`, let `R > 0`, `A > 0`, `B C : ℝ` satisfy
`π * A < |B|`, and let `E : ℕ → ℝ` satisfy `n * E(n) → 0` as `n → ∞`. Then for every `N : ℕ`,
there exists `n ≥ N` such that:
`R ^ n * ((A * n + C) * (1 - Re(l ^ n / z)) + B * Im(l ^ n / z) + E n) < 0`. -/
theorem infinite_negatives_of_gt_pi_mul_with_subdominant_tail
    {l z : ℂ} (hl : ‖l‖ = 1) (hz : ‖z‖ = 1) (hnt : ∀ k : ℕ, 1 ≤ k → l ^ k ≠ 1)
    {R A B : ℝ} (C : ℝ) (hR : 0 < R) (hA : 0 < A) (hBA : Real.pi * A < |B|)
    {E : ℕ → ℝ} (hE : Filter.Tendsto (fun n : ℕ => (n : ℝ) * E n) Filter.atTop (𝓝 0)) :
    ∀ N : ℕ, ∃ n ≥ N,
      R ^ n * ((A * (n : ℝ) + C) * (1 - (l ^ n / z).re) + B * (l ^ n / z).im + E n) < 0 := by
  intro N
  have hpi : 0 < Real.pi := Real.pi_pos
  have hB_pos : 0 < |B| := lt_trans (mul_pos hpi hA) hBA
  let μ : ℝ := |B| - Real.pi * A
  have hμ_pos : 0 < μ := sub_pos.mpr hBA
  let ε : ℝ := μ / (2 * Real.pi * A)
  have hε_pos : 0 < ε := div_pos hμ_pos (by positivity)
  have hπAε : Real.pi * A * (1 + ε) = |B| - μ / 2 := by
    dsimp [ε, μ]
    have hne : 2 * Real.pi * A ≠ 0 := by positivity
    field_simp [hne]
    ring
  let η : ℝ := min (1 / 4) (ε / 5)
  have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
  -- Extract `N_E` from `Tendsto (fun n => (n : ℝ) * E n) atTop (𝓝 0)` with radius `η ^ 2 * μ / 2`
  have hEvE : ∀ᶠ n : ℕ in Filter.atTop, |(n : ℝ) * E n| < η ^ 2 * μ / 2 := by
    have hball : Metric.ball (0 : ℝ) (η ^ 2 * μ / 2) ∈ 𝓝 (0 : ℝ) :=
      Metric.ball_mem_nhds 0 (by positivity)
    filter_upwards [hE hball] with n hn
    simpa [Real.dist_eq] using hn
  rw [Filter.eventually_atTop] at hEvE
  rcases hEvE with ⟨N_E, hN_E⟩
  -- Choose analytic cutoff `N_cut` ensuring `π * (1 + ε) / n ≤ π / 2`,
  -- `|C| * π * (1 + ε) / n ≤ μ / 6`, and `|B| * (π * (1 + ε) / n)^2 / 2 ≤ μ / 6`
  let K₁ : ℝ := 2 * (1 + ε)
  let K₂ : ℝ := 6 * |C| * Real.pi * (1 + ε) / μ
  let K₃ : ℝ := 6 * |B| * (Real.pi * (1 + ε)) ^ 2 / μ
  let N_cut : ℕ := max (max N N_E) (⌊max (max K₁ K₂) K₃⌋₊ + 1)
  obtain ⟨α₀, β₀, hα₀, htrig⟩ := unit_circle_nontorsion_param hl hz hnt
  -- Orient `(α, β)` according to the sign of `B` so `B * sin(2π(n α₀ - β₀)) = -2 |B| sin(π δ) cos(π δ)`
  have hHit : ∃ (n : ℕ), N_cut ≤ n ∧ 1 ≤ n ∧
      ∃ δ : ℝ,
        η ^ 2 < (n : ℝ) * δ ∧ (n : ℝ) * δ < 1 + ε ∧
        1 - (l ^ n / z).re = 2 * Real.sin (Real.pi * δ) ^ 2 ∧
        B * (l ^ n / z).im = -2 * |B| * Real.sin (Real.pi * δ) * Real.cos (Real.pi * δ) := by
    rcases lt_or_ge 0 B with hBgt | hBle
    · obtain ⟨n, m, hnN, hn1, hlow, hhigh⟩ :=
        exists_unbounded_two_sided_directed_hits hα₀ β₀ hε_pos N_cut
      let δ : ℝ := β₀ - (n : ℝ) * α₀ - (m : ℝ)
      refine ⟨n, hnN, hn1, δ, hlow, hhigh, ?_, ?_⟩
      · rw [(htrig n).1]
        have hang : 2 * Real.pi * ((n : ℝ) * α₀ - β₀) =
            -(2 * (Real.pi * δ)) - (m : ℝ) * (2 * Real.pi) := by
          dsimp [δ]; ring
        rw [hang, Real.cos_sub_int_mul_two_pi, Real.cos_neg, Real.cos_two_mul']
        have hsq := Real.cos_sq_add_sin_sq (Real.pi * δ)
        linear_combination -hsq
      · rw [(htrig n).2, abs_of_pos hBgt]
        have hang : 2 * Real.pi * ((n : ℝ) * α₀ - β₀) =
            -(2 * (Real.pi * δ)) - (m : ℝ) * (2 * Real.pi) := by
          dsimp [δ]; ring
        rw [hang, Real.sin_sub_int_mul_two_pi, Real.sin_neg, Real.sin_two_mul]
        ring
    · have hBlt : B < 0 := by
        rcases eq_or_lt_of_le hBle with rfl | hlt
        · exfalso; simp at hB_pos
        · exact hlt
      obtain ⟨n, m, hnN, hn1, hlow, hhigh⟩ :=
        exists_unbounded_two_sided_directed_hits (irrational_neg_of_irrational hα₀) (-β₀) hε_pos N_cut
      let δ : ℝ := -β₀ - (n : ℝ) * (-α₀) - (m : ℝ)
      refine ⟨n, hnN, hn1, δ, hlow, hhigh, ?_, ?_⟩
      · rw [(htrig n).1]
        have hang : 2 * Real.pi * ((n : ℝ) * α₀ - β₀) =
            2 * (Real.pi * δ) + (m : ℝ) * (2 * Real.pi) := by
          dsimp [δ]; ring
        rw [hang, Real.cos_add_int_mul_two_pi, Real.cos_two_mul']
        have hsq := Real.cos_sq_add_sin_sq (Real.pi * δ)
        linear_combination -hsq
      · rw [(htrig n).2, abs_of_neg hBlt]
        have hang : 2 * Real.pi * ((n : ℝ) * α₀ - β₀) =
            2 * (Real.pi * δ) + (m : ℝ) * (2 * Real.pi) := by
          dsimp [δ]; ring
        rw [hang, Real.sin_add_int_mul_two_pi, Real.sin_two_mul]
        ring
  rcases hHit with ⟨n, hn_cut, hn1, δ, hlow, hhigh, hre_eq, him_eq⟩
  have hn_ge_N : N ≤ n := le_trans (le_trans (le_max_left N N_E) (le_max_left _ _)) hn_cut
  have hn_ge_NE : N_E ≤ n := le_trans (le_trans (le_max_right N N_E) (le_max_left _ _)) hn_cut
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_gt_K : max (max K₁ K₂) K₃ < (n : ℝ) := by
    have h1 : max (max K₁ K₂) K₃ < ((⌊max (max K₁ K₂) K₃⌋₊ + 1 : ℕ) : ℝ) := by
      push_cast; exact Nat.lt_floor_add_one _
    have h2 : ((⌊max (max K₁ K₂) K₃⌋₊ + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast le_trans (le_max_right _ _) hn_cut
    exact lt_of_lt_of_le h1 h2
  have hK1_lt : K₁ < (n : ℝ) := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hn_gt_K
  have hK2_lt : K₂ < (n : ℝ) := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hn_gt_K
  have hK3_lt : K₃ < (n : ℝ) := lt_of_le_of_lt (le_max_right _ _) hn_gt_K
  have hδ_pos : 0 < δ := pos_of_mul_pos_right (lt_trans (by positivity) hlow) hn_pos.le
  have hδ_lt : δ < (1 + ε) / (n : ℝ) := (lt_div_iff₀' hn_pos).mpr hhigh
  set ψ : ℝ := Real.pi * δ
  have hψ_pos : 0 < ψ := mul_pos hpi hδ_pos
  have hψ_lt_bound : ψ < Real.pi * (1 + ε) / (n : ℝ) := by
    calc ψ = Real.pi * δ := rfl
      _ < Real.pi * ((1 + ε) / (n : ℝ)) := mul_lt_mul_of_pos_left hδ_lt hpi
      _ = Real.pi * (1 + ε) / (n : ℝ) := by ring
  have hψ_le_half_pi : ψ ≤ Real.pi / 2 := by
    have h1 : Real.pi * (1 + ε) / (n : ℝ) < Real.pi / 2 := by
      rw [div_lt_div_iff₀ hn_pos two_pos]
      have : 2 * (1 + ε) < (n : ℝ) := hK1_lt
      nlinarith
    linarith
  -- Trigonometric bounds from `Bounds.lean` (`sin_lt`, Jordan's `mul_le_sin`, `one_sub_sq_div_two_le_cos`)
  have hsin_lt : Real.sin ψ < Real.pi * (1 + ε) / (n : ℝ) :=
    lt_trans (Real.sin_lt hψ_pos) hψ_lt_bound
  have hsin_ge : 2 * η ^ 2 / (n : ℝ) < Real.sin ψ := by
    have hjordan : 2 / Real.pi * ψ ≤ Real.sin ψ := Real.mul_le_sin hψ_pos.le hψ_le_half_pi
    have hsimp : 2 / Real.pi * ψ = 2 * δ := by
      dsimp [ψ]; field_simp [hpi.ne']
    have h2δ : 2 * η ^ 2 / (n : ℝ) < 2 * δ := by
      rw [div_lt_iff₀ hn_pos]
      linarith
    linarith
  have hsin_pos : 0 < Real.sin ψ := lt_trans (by positivity) hsin_ge
  have hAnc_bound : (A * (n : ℝ) + C) * Real.sin ψ ≤ |B| - μ / 3 := by
    have hAnc_le : A * (n : ℝ) + C ≤ A * (n : ℝ) + |C| := by linarith [le_abs_self C]
    have hAnc_pos : 0 < A * (n : ℝ) + |C| := by positivity
    have hm1 : (A * (n : ℝ) + C) * Real.sin ψ ≤
        (A * (n : ℝ) + |C|) * (Real.pi * (1 + ε) / (n : ℝ)) := by
      calc (A * (n : ℝ) + C) * Real.sin ψ
          ≤ (A * (n : ℝ) + |C|) * Real.sin ψ := mul_le_mul_of_nonneg_right hAnc_le hsin_pos.le
        _ ≤ (A * (n : ℝ) + |C|) * (Real.pi * (1 + ε) / (n : ℝ)) :=
            mul_le_mul_of_nonneg_left hsin_lt.le hAnc_pos.le
    have hsplit : (A * (n : ℝ) + |C|) * (Real.pi * (1 + ε) / (n : ℝ)) =
        Real.pi * A * (1 + ε) + |C| * Real.pi * (1 + ε) / (n : ℝ) := by
      field_simp [hn_pos.ne']
    have hCterm : |C| * Real.pi * (1 + ε) / (n : ℝ) ≤ μ / 6 := by
      rw [div_le_div_iff₀ hn_pos (by norm_num)]
      have hk2 : 6 * |C| * Real.pi * (1 + ε) / μ < (n : ℝ) := hK2_lt
      have hm := (div_lt_iff₀ hμ_pos).mp hk2
      linarith
    linarith
  have hBcos_bound : |B| - μ / 6 ≤ |B| * Real.cos ψ := by
    have hcos_ge : 1 - ψ ^ 2 / 2 ≤ Real.cos ψ := Real.one_sub_sq_div_two_le_cos
    have hψ2 : ψ ^ 2 ≤ (Real.pi * (1 + ε) / (n : ℝ)) ^ 2 :=
      pow_le_pow_left₀ hψ_pos.le hψ_lt_bound.le 2
    have hBterm : |B| * (ψ ^ 2 / 2) ≤ μ / 6 := by
      have h1 : |B| * (ψ ^ 2 / 2) ≤ |B| * ((Real.pi * (1 + ε) / (n : ℝ)) ^ 2 / 2) := by
        nlinarith
      have h2 : |B| * ((Real.pi * (1 + ε) / (n : ℝ)) ^ 2 / 2) ≤ μ / 6 := by
        have hrew : |B| * ((Real.pi * (1 + ε) / (n : ℝ)) ^ 2 / 2) =
            |B| * (Real.pi * (1 + ε)) ^ 2 / (2 * (n : ℝ) ^ 2) := by
          field_simp [hn_pos.ne']
        rw [hrew, div_le_div_iff₀ (by positivity) (by norm_num)]
        have hk3 : 6 * |B| * (Real.pi * (1 + ε)) ^ 2 / μ < (n : ℝ) := hK3_lt
        have hm := (div_lt_iff₀ hμ_pos).mp hk3
        have hn_le_n2 : (n : ℝ) ≤ 2 * (n : ℝ) ^ 2 := by
          have hn1r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
          nlinarith
        have hmul_μ : μ * (n : ℝ) ≤ μ * (2 * (n : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hn_le_n2 hμ_pos.le
        linarith
      exact le_trans h1 h2
    have : |B| * (1 - ψ ^ 2 / 2) ≤ |B| * Real.cos ψ :=
      mul_le_mul_of_nonneg_left hcos_ge hB_pos.le
    linarith
  have hBracket_le : (A * (n : ℝ) + C) * Real.sin ψ - |B| * Real.cos ψ ≤ -μ / 6 := by
    linarith
  have hDom_eq : (A * (n : ℝ) + C) * (1 - (l ^ n / z).re) + B * (l ^ n / z).im =
      2 * Real.sin ψ * ((A * (n : ℝ) + C) * Real.sin ψ - |B| * Real.cos ψ) := by
    rw [hre_eq, him_eq]
    dsimp [ψ]
    ring
  have hn_Dom : (n : ℝ) * ((A * (n : ℝ) + C) * (1 - (l ^ n / z).re) + B * (l ^ n / z).im) <
      -(2 / 3 : ℝ) * η ^ 2 * μ := by
    rw [hDom_eq]
    have h2sin_gt : 4 * η ^ 2 < (n : ℝ) * (2 * Real.sin ψ) := by
      have hm := (div_lt_iff₀ hn_pos).mp hsin_ge
      linarith
    have h1 : (n : ℝ) * (2 * Real.sin ψ * ((A * (n : ℝ) + C) * Real.sin ψ - |B| * Real.cos ψ)) ≤
        ((n : ℝ) * (2 * Real.sin ψ)) * (-μ / 6) := by
      have : (n : ℝ) * (2 * Real.sin ψ * ((A * (n : ℝ) + C) * Real.sin ψ - |B| * Real.cos ψ)) =
          ((n : ℝ) * (2 * Real.sin ψ)) * ((A * (n : ℝ) + C) * Real.sin ψ - |B| * Real.cos ψ) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left hBracket_le (by positivity)
    have h2 : ((n : ℝ) * (2 * Real.sin ψ)) * (-μ / 6) < (4 * η ^ 2) * (-μ / 6) := by
      have hneg_μ : -μ / 6 < 0 := by linarith
      exact mul_lt_mul_of_neg_right h2sin_gt hneg_μ
    linarith
  have hn_E : (n : ℝ) * E n < η ^ 2 * μ / 2 :=
    lt_of_le_of_lt (le_abs_self _) (hN_E n hn_ge_NE)
  have hn_sum_neg :
      (n : ℝ) * ((A * (n : ℝ) + C) * (1 - (l ^ n / z).re) + B * (l ^ n / z).im + E n) < 0 := by
    have : (0 : ℝ) < η ^ 2 * μ := by positivity
    linarith
  have hsum_neg :
      (A * (n : ℝ) + C) * (1 - (l ^ n / z).re) + B * (l ^ n / z).im + E n < 0 := by
    by_contra hGe
    push Not at hGe
    have : 0 ≤ (n : ℝ) * ((A * (n : ℝ) + C) * (1 - (l ^ n / z).re) + B * (l ^ n / z).im + E n) :=
      mul_nonneg hn_pos.le hGe
    linarith
  refine ⟨n, hn_ge_N, ?_⟩
  exact mul_neg_of_pos_of_neg (pow_pos hR n) hsum_neg

/-- **Corollary 3a (`¬ UltimatePositivity` for `|B| > π * A` with `o(1 / n)` Subdominant Tail):** -/
theorem not_eventually_nonneg_of_gt_pi_mul_with_subdominant_tail
    {l z : ℂ} (hl : ‖l‖ = 1) (hz : ‖z‖ = 1) (hnt : ∀ k : ℕ, 1 ≤ k → l ^ k ≠ 1)
    {R A B : ℝ} (C : ℝ) (hR : 0 < R) (hA : 0 < A) (hBA : Real.pi * A < |B|)
    {E : ℕ → ℝ} (hE : Filter.Tendsto (fun n : ℕ => (n : ℝ) * E n) Filter.atTop (𝓝 0)) :
    ¬ (∀ᶠ n : ℕ in Filter.atTop,
        0 ≤ R ^ n * ((A * (n : ℝ) + C) * (1 - (l ^ n / z).re) + B * (l ^ n / z).im + E n)) := by
  intro hEv
  rw [Filter.eventually_atTop] at hEv
  rcases hEv with ⟨N, hN⟩
  obtain ⟨n, hnN, hneg⟩ :=
    infinite_negatives_of_gt_pi_mul_with_subdominant_tail hl hz hnt C hR hA hBA hE N
  exact absurd (hN n hnN) (not_le.mpr hneg)

/-- **Corollary 3b (Pure Critical Normal Form `E = 0` — Sharp `(π, 7)` Gap Below `IsCriticalClass 7`):**
For any residue-class sequence matching `SkolemPositivity.IsCriticalClass`'s dominant normal form
`u(m) = R^m * ((A * m + C) * (1 - Re(l^m / z)) + B * Im(l^m / z))` (such as pure Order-6
`dominantCount = 6` recurrences, which have zero subdominant roots) with non-torsion `l` and
`**π * A < |B|**`, `u` fails `UltimatePositivity` (`¬ ∀ᶠ m in atTop, 0 ≤ u m`). -/
theorem not_eventually_nonneg_of_pure_critical_gt_pi
    {l z : ℂ} (hl : ‖l‖ = 1) (hz : ‖z‖ = 1) (hnt : ∀ k : ℕ, 1 ≤ k → l ^ k ≠ 1)
    {R A B : ℝ} (C : ℝ) (hR : 0 < R) (hA : 0 < A) (hBA : Real.pi * A < |B|) :
    ¬ (∀ᶠ m : ℕ in Filter.atTop,
        0 ≤ R ^ m * ((A * (m : ℝ) + C) * (1 - (l ^ m / z).re) + B * (l ^ m / z).im)) := by
  have hE0 : Filter.Tendsto (fun m : ℕ => (m : ℝ) * (0 : ℝ)) Filter.atTop (𝓝 0) := by
    simp
  have hmain :=
    not_eventually_nonneg_of_gt_pi_mul_with_subdominant_tail hl hz hnt C hR hA hBA hE0
  simpa using hmain

end

/-! ## 5. Compile-Time Transitive Foundational Dependency Check -/

section DependencyAudit

open Lean Elab Command

run_cmd do
  let targets : List Name := [
    ``Order6CriticalThresholdPi.two_gap_circle_predecessor,
    ``Order6CriticalThresholdPi.exists_unbounded_two_sided_directed_hits,
    ``Order6CriticalThresholdPi.infinite_negatives_of_gt_pi_mul_with_subdominant_tail,
    ``Order6CriticalThresholdPi.not_eventually_nonneg_of_gt_pi_mul_with_subdominant_tail,
    ``Order6CriticalThresholdPi.not_eventually_nonneg_of_pure_critical_gt_pi
  ]
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for thm in targets do
    let deps ← collectAxioms thm
    for dep in deps do
      if dep ∉ allowed then
        throwError m!"Unexpected foundational dependency in {thm}: {dep}"

#print axioms Order6CriticalThresholdPi.two_gap_circle_predecessor
#print axioms Order6CriticalThresholdPi.exists_unbounded_two_sided_directed_hits
#print axioms Order6CriticalThresholdPi.infinite_negatives_of_gt_pi_mul_with_subdominant_tail
#print axioms Order6CriticalThresholdPi.not_eventually_nonneg_of_gt_pi_mul_with_subdominant_tail
#print axioms Order6CriticalThresholdPi.not_eventually_nonneg_of_pure_critical_gt_pi

end DependencyAudit

end Order6CriticalThresholdPi
