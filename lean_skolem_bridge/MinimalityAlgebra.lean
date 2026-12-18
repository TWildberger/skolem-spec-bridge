module

/-!
# Pure-`Init` Stern–Brocot Unit-Circle Algebra & Anchored Block Soundness (`MinimalityAlgebra.lean`)

Zero external imports (Lean `Init` only), zero `sorry`, zero `native_decide`, zero custom axioms.
Provides the universal algebraic lemmas behind:
1. End-to-end 6-kernel minimality of Variant B's 69-digit first negative index `q_149` across all
   `1 ≤ n < q_149` (`9.277 × 10^68` steps) and composite multiple `2 * q_497`;
2. End-to-end 6-kernel exact 1st (`27,513,881`) and 2nd (`1,563,788,298,087`) negative-index
   certificates for inhomogeneous Variant C across `1.56 × 10^12` steps via 7 anchored blocks.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace SkolemSpecBridge.Minimality

/-- Exact Gaussian-integer powers `(Re((-7 + 24i)^n), Im((-7 + 24i)^n))`. -/
def gPow : Nat → Int × Int
  | 0 => (1, 0)
  | n + 1 =>
    let p := gPow n
    (-7 * p.1 - 24 * p.2, 24 * p.1 - 7 * p.2)

/-- `25^n` as `Int`. -/
abbrev pow25 (n : Nat) : Int := (25 : Int) ^ n

/-- Closed-form integer expression `25 * n * (25^n - Re(γ^n)) + Im(γ^n)` for Variant B (`B_0 = 1`). -/
def unitKickCF (n : Nat) : Int :=
  let g := gPow n
  25 * (n : Int) * (pow25 n - g.1) + g.2

/-- Closed-form integer expression `(25 * n + 25) * (13 * 25^n - (5 Re + 12 Im)) + (5 Im - 12 Re)`
for inhomogeneous Variant C (`z_0 = (5 + 12i)/13`). -/
def variantCCF (n : Nat) : Int :=
  let g := gPow n
  (25 * (n : Int) + 25) * (13 * pow25 n - (5 * g.1 + 12 * g.2)) + (5 * g.2 - 12 * g.1)

def intAbs (x : Int) : Int := if 0 ≤ x then x else -x

theorem intAbs_nonneg (x : Int) : 0 ≤ intAbs x := by
  unfold intAbs; split <;> omega

theorem intAbs_add_le (x y : Int) : intAbs (x + y) ≤ intAbs x + intAbs y := by
  unfold intAbs; repeat split <;> omega

theorem intAbs_sub_le (x y : Int) : intAbs (x - y) ≤ intAbs x + intAbs y := by
  unfold intAbs; repeat split <;> omega

theorem intAbs_mul (x y : Int) : intAbs (x * y) = intAbs x * intAbs y := by
  unfold intAbs
  by_cases hx : 0 ≤ x <;> by_cases hy : 0 ≤ y <;> simp [hx, hy]
  · have hxy : 0 ≤ x * y := Int.mul_nonneg hx hy
    omega
  · have hy2 : y ≤ 0 := by omega
    have hxy : x * y ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos hx hy2
    by_cases h0 : 0 ≤ x * y
    · have hz : x * y = 0 := by omega
      rw [hz]; grind
    · simp [h0]; grind
  · have hx2 : x ≤ 0 := by omega
    have hxy : x * y ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg hx2 hy
    by_cases h0 : 0 ≤ x * y
    · have hz : x * y = 0 := by omega
      rw [hz]; grind
    · simp [h0]; grind
  · have hx2 : 0 ≤ -x := by omega
    have hy2 : 0 ≤ -y := by omega
    have hxy : 0 ≤ (-x) * (-y) := Int.mul_nonneg hx2 hy2
    have heq : (-x) * (-y) = x * y := by grind
    rw [heq] at hxy
    simp [hxy]; grind

theorem int_mul_le_mul_nonneg {a b c d : Int} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hab : a ≤ b) (hcd : c ≤ d) : a * c ≤ b * d :=
  Int.le_trans (Int.mul_le_mul_of_nonneg_left hcd ha)
    (Int.mul_le_mul_of_nonneg_right hab (Int.le_trans hc hcd))

theorem int_mul_lt_mul_pos {a b c d : Int} (ha : 0 ≤ a) (hc : 0 < c)
    (hab : a < b) (hcd : c ≤ d) : a * c < b * d := by
  have h1 : a * c ≤ a * d := Int.mul_le_mul_of_nonneg_left hcd ha
  have hd : 0 < d := by omega
  have h2 : a * d < b * d := Int.mul_lt_mul_of_pos_right hab hd
  omega

theorem int_cancel_pos_right {a b d : Int} (hd : 0 < d) (h : a * d < b * d) : a < b := by
  by_cases hab : a < b
  · exact hab
  · have hge : b ≤ a := by omega
    have hmul : b * d ≤ a * d := Int.mul_le_mul_of_nonneg_right hge (Int.le_of_lt hd)
    omega

theorem int_cancel_le_pos_right {a b d : Int} (hd : 0 < d) (h : a * d ≤ b * d) : a ≤ b := by
  by_cases hab : a ≤ b
  · exact hab
  · have hgt : b < a := by omega
    have hmul : b * d < a * d := Int.mul_lt_mul_of_pos_right hgt hd
    omega

theorem int_sq_nonneg (x : Int) : 0 ≤ x ^ 2 := by
  have h : x ^ 2 = x * x := by grind
  rw [h]
  by_cases hx : 0 ≤ x
  · exact Int.mul_nonneg hx hx
  · have hnx : 0 ≤ -x := by omega
    have hp : 0 ≤ (-x) * (-x) := Int.mul_nonneg hnx hnx
    have heq : (-x) * (-x) = x * x := by grind
    omega

theorem nonneg_lt_iff_sq_lt {u v : Int} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    u < v ↔ u ^ 2 < v ^ 2 := by
  have hu2 : u ^ 2 = u * u := by grind
  have hv2 : v ^ 2 = v * v := by grind
  rw [hu2, hv2]
  constructor
  · intro hlt
    by_cases hu0 : u = 0
    · subst hu0
      have hvpos : 0 < v := by omega
      simpa using Int.mul_pos hvpos hvpos
    · have hupos : 0 < u := by omega
      exact int_mul_lt_mul_pos hu hupos hlt (Int.le_of_lt hlt)
  · intro hsq
    by_cases hlt : u < v
    · exact hlt
    · have hge : v ≤ u := by omega
      have hmul : v * v ≤ u * u := int_mul_le_mul_nonneg hv hv hge hge
      omega

theorem nonneg_le_iff_sq_le {u v : Int} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    u ≤ v ↔ u ^ 2 ≤ v ^ 2 := by
  constructor
  · intro hle
    have hu2 : u ^ 2 = u * u := by grind
    have hv2 : v ^ 2 = v * v := by grind
    rw [hu2, hv2]
    exact int_mul_le_mul_nonneg hu hu hle hle
  · intro hsq
    by_cases hle : u ≤ v
    · exact hle
    · have hlt : v < u := by omega
      have hsqlt : v ^ 2 < u ^ 2 := (nonneg_lt_iff_sq_lt hv hu).mp hlt
      omega

/-! ## 1. Unit-Circle Gaussian Identities & Modulo-5 Non-Vanishing -/

theorem pow25_pos : ∀ e : Nat, 0 < pow25 e
  | 0 => by decide
  | e + 1 => by
      have ih : 0 < (25 : Int) ^ e := pow25_pos e
      unfold pow25
      rw [Int.pow_succ]
      exact Int.mul_pos ih (by decide)

theorem pow25_add (e1 : Nat) : ∀ e2 : Nat, pow25 (e1 + e2) = pow25 e1 * pow25 e2
  | 0 => by
      have h0 : pow25 0 = 1 := rfl
      rw [Nat.add_zero, h0, Int.mul_one]
  | e2 + 1 => by
      have h1 : e1 + (e2 + 1) = (e1 + e2) + 1 := by omega
      unfold pow25 at *
      rw [h1, Int.pow_succ, Int.pow_succ]
      have ih := pow25_add e1 e2
      unfold pow25 at ih
      rw [ih]
      grind

theorem gPow_norm_sq : ∀ e : Nat, (gPow e).1 ^ 2 + (gPow e).2 ^ 2 = (pow25 e) ^ 2
  | 0 => by decide
  | e + 1 => by
      have ih := gPow_norm_sq e
      have hp : pow25 (e + 1) = pow25 e * 25 := Int.pow_succ 25 e
      simp only [gPow, hp]
      grind

theorem gPow_add (e1 : Nat) : ∀ e2 : Nat,
    gPow (e1 + e2) =
      let g1 := gPow e1
      let g2 := gPow e2
      (g1.1 * g2.1 - g1.2 * g2.2, g1.1 * g2.2 + g1.2 * g2.1)
  | 0 => by ext <;> dsimp [gPow] <;> grind
  | e2 + 1 => by
      have h1 : e1 + (e2 + 1) = (e1 + e2) + 1 := by omega
      rw [h1]
      simp only [gPow]
      rw [gPow_add e1 e2]
      ext <;> dsimp only <;> grind

theorem gPow_sub {m n : Nat} (hle : n ≤ m) :
    (gPow (m - n)).1 * (pow25 n) ^ 2 = (gPow m).1 * (gPow n).1 + (gPow m).2 * (gPow n).2 ∧
    (gPow (m - n)).2 * (pow25 n) ^ 2 = (gPow m).2 * (gPow n).1 - (gPow m).1 * (gPow n).2 := by
  have hmk : (m - n) + n = m := Nat.sub_add_cancel hle
  have hAdd := gPow_add (m - n) n
  rw [hmk] at hAdd
  have hNorm := gPow_norm_sq n
  have h1 : (gPow m).1 = (gPow (m - n)).1 * (gPow n).1 - (gPow (m - n)).2 * (gPow n).2 :=
    congrArg Prod.fst hAdd
  have h2 : (gPow m).2 = (gPow (m - n)).1 * (gPow n).2 + (gPow (m - n)).2 * (gPow n).1 :=
    congrArg Prod.snd hAdd
  rw [h1, h2]
  constructor <;> grind

theorem gPow_comp_le (e : Nat) :
    intAbs (gPow e).1 ≤ pow25 e ∧ intAbs (gPow e).2 ≤ pow25 e := by
  let A := (gPow e).1
  let C := (gPow e).2
  let D := pow25 e
  have hNorm : A ^ 2 + C ^ 2 = D ^ 2 := gPow_norm_sq e
  have hD0 : 0 ≤ D := Int.le_of_lt (pow25_pos e)
  have hAbsSq : ∀ x : Int, (intAbs x) ^ 2 = x ^ 2 := by
    intro x; unfold intAbs; split <;> grind
  constructor
  · apply (nonneg_le_iff_sq_le (intAbs_nonneg A) hD0).mpr
    rw [hAbsSq A]
    have hC2 := int_sq_nonneg C
    omega
  · apply (nonneg_le_iff_sq_le (intAbs_nonneg C) hD0).mpr
    rw [hAbsSq C]
    have hA2 := int_sq_nonneg A
    omega

theorem gPow_mod5 : ∀ n : Nat, 1 ≤ n → (gPow n).1 % 5 = 3 ∧ (gPow n).2 % 5 = 4
  | 0, h => by omega
  | 1, _ => by decide
  | n + 2, _ => by
      obtain ⟨h1, h2⟩ := gPow_mod5 (n + 1) (by omega)
      have hstep : gPow (n + 2) =
          (-7 * (gPow (n + 1)).1 - 24 * (gPow (n + 1)).2,
           24 * (gPow (n + 1)).1 - 7 * (gPow (n + 1)).2) := rfl
      rw [hstep]
      omega

theorem gPow_im_ne_zero {n : Nat} (hn : 1 ≤ n) : (gPow n).2 ≠ 0 := by
  have h := (gPow_mod5 n hn).2
  omega

theorem rotY_ne_zero (n : Nat) : 5 * (gPow n).2 - 12 * (gPow n).1 ≠ 0 := by
  cases n with
  | zero => decide
  | succ k =>
      have h := (gPow_mod5 (k + 1) (by omega)).1
      omega

theorem cos_lt_iff_sin_gt {m n : Nat} (hAm : 0 ≤ (gPow m).1) (hAn : 0 ≤ (gPow n).1) :
    intAbs (gPow m).2 * pow25 n < intAbs (gPow n).2 * pow25 m ↔
      (gPow n).1 * pow25 m < (gPow m).1 * pow25 n := by
  let Dm := pow25 m
  let Dn := pow25 n
  have hDm : 0 ≤ Dm := Int.le_of_lt (pow25_pos m)
  have hDn : 0 ≤ Dn := Int.le_of_lt (pow25_pos n)
  have hL0 : 0 ≤ intAbs (gPow m).2 * Dn := Int.mul_nonneg (intAbs_nonneg _) hDn
  have hR0 : 0 ≤ intAbs (gPow n).2 * Dm := Int.mul_nonneg (intAbs_nonneg _) hDm
  have hX1 : 0 ≤ (gPow n).1 * Dm := Int.mul_nonneg hAn hDm
  have hX2 : 0 ≤ (gPow m).1 * Dn := Int.mul_nonneg hAm hDn
  rw [nonneg_lt_iff_sq_lt hL0 hR0, nonneg_lt_iff_sq_lt hX1 hX2]
  have hAbsSq : ∀ x : Int, (intAbs x) ^ 2 = x ^ 2 := by
    intro x; unfold intAbs; split <;> grind
  have hNm := gPow_norm_sq m
  have hNn := gPow_norm_sq n
  have hIdL : (intAbs (gPow m).2 * Dn) ^ 2 = (intAbs (gPow m).2) ^ 2 * Dn ^ 2 := by grind
  have hIdR : (intAbs (gPow n).2 * Dm) ^ 2 = (intAbs (gPow n).2) ^ 2 * Dm ^ 2 := by grind
  rw [hIdL, hIdR, hAbsSq, hAbsSq]
  have hEq : ((gPow m).1 * Dn) ^ 2 + (gPow m).2 ^ 2 * Dn ^ 2 =
      ((gPow n).1 * Dm) ^ 2 + (gPow n).2 ^ 2 * Dm ^ 2 := by grind
  omega

/-! ## 2. Exact Sign Characterizations for Variant B (`unitKickCF`) and Variant C (`variantCCF`) -/

theorem unitKick_pos_of_not_fourth_quad {n : Nat} (hn : 1 ≤ n)
    (h : (gPow n).1 ≤ 0 ∨ 0 ≤ (gPow n).2) : 0 < unitKickCF n := by
  unfold unitKickCF
  dsimp only
  have hD : 0 < pow25 n := pow25_pos n
  obtain ⟨hAle, hCle⟩ := gPow_comp_le n
  have hAhi : (gPow n).1 ≤ pow25 n := by unfold intAbs at hAle; split at hAle <;> omega
  have hClo : -pow25 n ≤ (gPow n).2 := by unfold intAbs at hCle; split at hCle <;> omega
  rcases h with hAn | hCn
  · have hDiff : pow25 n ≤ pow25 n - (gPow n).1 := by omega
    have hN : (1 : Int) ≤ (n : Int) := by omega
    have hMul : 25 * 1 * pow25 n ≤ 25 * (n : Int) * (pow25 n - (gPow n).1) :=
      int_mul_le_mul_nonneg (by omega) (by omega) (by omega) hDiff
    omega
  · have hNe : (gPow n).2 ≠ 0 := gPow_im_ne_zero hn
    have hCpos : 0 < (gPow n).2 := by omega
    have hTerm1 : 0 ≤ 25 * (n : Int) * (pow25 n - (gPow n).1) :=
      Int.mul_nonneg (by omega) (by omega)
    omega

theorem unitKick_pos_of_sin_gt_two {n : Nat}
    (hAn : 0 < (gPow n).1) (hCn : (gPow n).2 < 0)
    (hSin : 2 * pow25 n < 25 * (n : Int) * (-(gPow n).2)) :
    0 < unitKickCF n := by
  unfold unitKickCF
  dsimp only
  let A := (gPow n).1
  let C := (gPow n).2
  let D := pow25 n
  have hD : 0 < D := pow25_pos n
  obtain ⟨hAle, _⟩ := gPow_comp_le n
  have hAhi : A ≤ D := by unfold intAbs at hAle; split at hAle <;> omega
  have hNorm : A ^ 2 + C ^ 2 = D ^ 2 := gPow_norm_sq n
  have hId : (D + A) * (25 * (n : Int) * (D - A) + C) =
      (-C) * (25 * (n : Int) * (-C) - (D + A)) := by grind
  have hBracket : 0 < 25 * (n : Int) * (-C) - (D + A) := by grind
  have hProd : 0 < (D + A) * (25 * (n : Int) * (D - A) + C) := by
    rw [hId]
    exact Int.mul_pos (by omega) hBracket
  have hDA : 0 < D + A := by omega
  by_cases hPos : 0 < 25 * (n : Int) * (D - A) + C
  · exact hPos
  · have hLe : 25 * (n : Int) * (D - A) + C ≤ 0 := by omega
    have hNonpos : (D + A) * (25 * (n : Int) * (D - A) + C) ≤ 0 :=
      Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt hDA) hLe
    omega

theorem unitKick_neg_of_conjugate_lt {n : Nat}
    (hAn : 0 < pow25 n + (gPow n).1) (hCn : (gPow n).2 < 0)
    (hSin : 25 * (n : Int) * (-(gPow n).2) < pow25 n + (gPow n).1) :
    unitKickCF n < 0 := by
  unfold unitKickCF
  dsimp only
  let A := (gPow n).1
  let C := (gPow n).2
  let D := pow25 n
  have hNorm : A ^ 2 + C ^ 2 = D ^ 2 := gPow_norm_sq n
  have hId : (D + A) * (25 * (n : Int) * (D - A) + C) =
      (-C) * (25 * (n : Int) * (-C) - (D + A)) := by grind
  have hProd : (D + A) * (25 * (n : Int) * (D - A) + C) < 0 := by
    rw [hId]
    exact Int.mul_neg_of_pos_of_neg (by grind) (by grind)
  by_cases hNeg : 25 * (n : Int) * (D - A) + C < 0
  · exact hNeg
  · have hGe : 0 ≤ 25 * (n : Int) * (D - A) + C := by omega
    have hNonneg : 0 ≤ (D + A) * (25 * (n : Int) * (D - A) + C) :=
      Int.mul_nonneg (Int.le_of_lt hAn) hGe
    omega

/-! ## 3. Parameterized Dyadic Complex-Ball Engine (`BallValid S e b`) -/

abbrev ComplexBall := Int × Int × Int

def cballMul (S : Int) : ComplexBall → ComplexBall → ComplexBall
  | (x1, y1, r1), (x2, y2, r2) =>
    ((x1 * x2 - y1 * y2) / S, (x1 * y2 + y1 * x2) / S,
     2 * r1 + ((intAbs x1 + intAbs y1) * r2) / S + 2)

def wBaseBall (S : Int) : ComplexBall := ((-7 * S) / 25, (24 * S) / 25, 1)

def BallValid (S : Int) (e : Nat) (b : ComplexBall) : Prop :=
  let D := pow25 e
  let g := gPow e
  0 ≤ b.2.2 ∧
  intAbs (S * g.1 - b.1 * D) ≤ b.2.2 * D ∧
  intAbs (S * g.2 - b.2.1 * D) ≤ b.2.2 * D

theorem ball_x_bounds {S : Int} {e : Nat} {b : ComplexBall} (hv : BallValid S e b) :
    (b.1 - b.2.2) * pow25 e ≤ S * (gPow e).1 ∧ S * (gPow e).1 ≤ (b.1 + b.2.2) * pow25 e := by
  rcases b with ⟨cx, cy, r⟩
  obtain ⟨_, hx, _⟩ := hv
  dsimp only at hx ⊢
  unfold intAbs at hx
  split at hx <;> constructor <;> grind

theorem ball_y_bounds {S : Int} {e : Nat} {b : ComplexBall} (hv : BallValid S e b) :
    (b.2.1 - b.2.2) * pow25 e ≤ S * (gPow e).2 ∧ S * (gPow e).2 ≤ (b.2.1 + b.2.2) * pow25 e := by
  rcases b with ⟨cx, cy, r⟩
  obtain ⟨_, _, hy⟩ := hv
  dsimp only at hy ⊢
  unfold intAbs at hy
  split at hy <;> constructor <;> grind

theorem cballMul_valid (S : Int) (hSpos : 0 < S) {e1 e2 : Nat} {b1 b2 : ComplexBall}
    (hv1 : BallValid S e1 b1) (hv2 : BallValid S e2 b2) :
    BallValid S (e1 + e2) (cballMul S b1 b2) := by
  rcases b1 with ⟨x1, y1, r1⟩
  rcases b2 with ⟨x2, y2, r2⟩
  unfold BallValid at hv1 hv2
  dsimp only at hv1 hv2
  rcases hv1 with ⟨hr1, hx1, hy1⟩
  rcases hv2 with ⟨hr2, hx2, hy2⟩
  unfold BallValid cballMul
  dsimp only
  have hSne : S ≠ 0 := by omega
  have hD1 : 0 ≤ pow25 e1 := Int.le_of_lt (pow25_pos e1)
  have hD2 : 0 ≤ pow25 e2 := Int.le_of_lt (pow25_pos e2)
  have hD12 : pow25 (e1 + e2) = pow25 e1 * pow25 e2 := pow25_add e1 e2
  have hG12 := gPow_add e1 e2
  obtain ⟨hA2le, hC2le⟩ := gPow_comp_le e2
  rw [hD12, hG12]
  dsimp only
  generalize pow25 e1 = D1 at hD1 hx1 hy1 ⊢
  generalize pow25 e2 = D2 at hD2 hx2 hy2 hA2le hC2le ⊢
  generalize (gPow e1).1 = A1 at hx1 ⊢
  generalize (gPow e1).2 = C1 at hy1 ⊢
  generalize (gPow e2).1 = A2 at hx2 hA2le ⊢
  generalize (gPow e2).2 = C2 at hy2 hC2le ⊢
  have hKnonneg : 0 ≤ (intAbs x1 + intAbs y1) * r2 :=
    Int.mul_nonneg (by have := intAbs_nonneg x1; have := intAbs_nonneg y1; omega) hr2
  have hKdivNonneg : 0 ≤ ((intAbs x1 + intAbs y1) * r2) / S :=
    Int.ediv_nonneg hKnonneg (Int.le_of_lt hSpos)
  have hNrNonneg : 0 ≤ 2 * r1 + ((intAbs x1 + intAbs y1) * r2) / S + 2 := by omega
  have hRemBound : ∀ raw : Int, intAbs (raw - S * (raw / S)) ≤ S := by
    intro raw
    have hdm := Int.mul_ediv_add_emod raw S
    have hm0 := Int.emod_nonneg raw hSne
    have hmlt := Int.emod_lt_of_pos raw hSpos
    have hrem : raw - S * (raw / S) = raw % S := by omega
    rw [hrem]
    unfold intAbs; split <;> omega
  have hCancelS : ∀ u B : Int, intAbs (S * u) ≤ S * B → intAbs u ≤ B := by
    intro u B h
    rw [intAbs_mul] at h
    have hSAbs : intAbs S = S := by unfold intAbs; split <;> omega
    rw [hSAbs] at h
    by_cases hle : intAbs u ≤ B
    · exact hle
    · have hgt : B + 1 ≤ intAbs u := by omega
      have hmul : S * (B + 1) ≤ S * intAbs u := Int.mul_le_mul_of_nonneg_left hgt (Int.le_of_lt hSpos)
      have hDist : S * (B + 1) = S * B + S := by grind
      omega
  have hSAbs : intAbs S = S := by unfold intAbs; split <;> omega
  have hD1Abs : intAbs D1 = D1 := by unfold intAbs; split <;> omega
  have hD12Abs : intAbs (D1 * D2) = D1 * D2 := by
    have hp : 0 ≤ D1 * D2 := Int.mul_nonneg hD1 hD2
    unfold intAbs; split <;> omega
  have hKmul : (r1 * D1) * (S * D2) + (intAbs x1 * D1) * (r2 * D2) +
      ((r1 * D1) * (S * D2) + (intAbs y1 * D1) * (r2 * D2)) + S * (D1 * D2) ≤
      S * ((2 * r1 + ((intAbs x1 + intAbs y1) * r2) / S + 2) * (D1 * D2)) := by
    have hEq : (r1 * D1) * (S * D2) + (intAbs x1 * D1) * (r2 * D2) +
        ((r1 * D1) * (S * D2) + (intAbs y1 * D1) * (r2 * D2)) + S * (D1 * D2) =
        (2 * S * r1 + ((intAbs x1 + intAbs y1) * r2) + S) * (D1 * D2) := by grind
    have hdm := Int.mul_ediv_add_emod ((intAbs x1 + intAbs y1) * r2) S
    have hmlt := Int.emod_lt_of_pos ((intAbs x1 + intAbs y1) * r2) hSpos
    have hBr : 2 * S * r1 + ((intAbs x1 + intAbs y1) * r2) + S ≤
        S * (2 * r1 + ((intAbs x1 + intAbs y1) * r2) / S + 2) := by grind
    have hRhs : S * (2 * r1 + ((intAbs x1 + intAbs y1) * r2) / S + 2) * (D1 * D2) =
        S * ((2 * r1 + ((intAbs x1 + intAbs y1) * r2) / S + 2) * (D1 * D2)) := by grind
    rw [hEq, ← hRhs]
    exact Int.mul_le_mul_of_nonneg_right hBr (Int.mul_nonneg hD1 hD2)
  refine ⟨hNrNonneg, ?_, ?_⟩
  · apply hCancelS
    have hId : S * (S * (A1 * A2 - C1 * C2) - ((x1 * x2 - y1 * y2) / S) * (D1 * D2)) =
        (((S * A1 - x1 * D1) * (S * A2) + (x1 * D1) * (S * A2 - x2 * D2)) -
         ((S * C1 - y1 * D1) * (S * C2) + (y1 * D1) * (S * C2 - y2 * D2))) +
        ((x1 * x2 - y1 * y2) - S * ((x1 * x2 - y1 * y2) / S)) * (D1 * D2) := by grind
    rw [hId]
    have ht1 : intAbs ((S * A1 - x1 * D1) * (S * A2)) ≤ (r1 * D1) * (S * D2) := by
      rw [intAbs_mul, intAbs_mul, hSAbs]
      exact int_mul_le_mul_nonneg (intAbs_nonneg _) (Int.mul_nonneg (Int.le_of_lt hSpos) (intAbs_nonneg _))
        hx1 (Int.mul_le_mul_of_nonneg_left hA2le (Int.le_of_lt hSpos))
    have ht2 : intAbs ((x1 * D1) * (S * A2 - x2 * D2)) ≤ (intAbs x1 * D1) * (r2 * D2) := by
      rw [intAbs_mul, intAbs_mul, hD1Abs]
      exact Int.mul_le_mul_of_nonneg_left hx2 (Int.mul_nonneg (intAbs_nonneg _) hD1)
    have ht3 : intAbs ((S * C1 - y1 * D1) * (S * C2)) ≤ (r1 * D1) * (S * D2) := by
      rw [intAbs_mul, intAbs_mul, hSAbs]
      exact int_mul_le_mul_nonneg (intAbs_nonneg _) (Int.mul_nonneg (Int.le_of_lt hSpos) (intAbs_nonneg _))
        hy1 (Int.mul_le_mul_of_nonneg_left hC2le (Int.le_of_lt hSpos))
    have ht4 : intAbs ((y1 * D1) * (S * C2 - y2 * D2)) ≤ (intAbs y1 * D1) * (r2 * D2) := by
      rw [intAbs_mul, intAbs_mul, hD1Abs]
      exact Int.mul_le_mul_of_nonneg_left hy2 (Int.mul_nonneg (intAbs_nonneg _) hD1)
    have ht5 : intAbs (((x1 * x2 - y1 * y2) - S * ((x1 * x2 - y1 * y2) / S)) * (D1 * D2)) ≤ S * (D1 * D2) := by
      rw [intAbs_mul, hD12Abs]
      exact Int.mul_le_mul_of_nonneg_right (hRemBound _) (Int.mul_nonneg hD1 hD2)
    have hT1 := intAbs_add_le
      (((S * A1 - x1 * D1) * (S * A2) + (x1 * D1) * (S * A2 - x2 * D2)) -
       ((S * C1 - y1 * D1) * (S * C2) + (y1 * D1) * (S * C2 - y2 * D2)))
      (((x1 * x2 - y1 * y2) - S * ((x1 * x2 - y1 * y2) / S)) * (D1 * D2))
    have hT2 := intAbs_sub_le
      ((S * A1 - x1 * D1) * (S * A2) + (x1 * D1) * (S * A2 - x2 * D2))
      ((S * C1 - y1 * D1) * (S * C2) + (y1 * D1) * (S * C2 - y2 * D2))
    have hT3 := intAbs_add_le ((S * A1 - x1 * D1) * (S * A2)) ((x1 * D1) * (S * A2 - x2 * D2))
    have hT4 := intAbs_add_le ((S * C1 - y1 * D1) * (S * C2)) ((y1 * D1) * (S * C2 - y2 * D2))
    omega
  · apply hCancelS
    have hId : S * (S * (A1 * C2 + C1 * A2) - ((x1 * y2 + y1 * x2) / S) * (D1 * D2)) =
        (((S * A1 - x1 * D1) * (S * C2) + (x1 * D1) * (S * C2 - y2 * D2)) +
         ((S * C1 - y1 * D1) * (S * A2) + (y1 * D1) * (S * A2 - x2 * D2))) +
        ((x1 * y2 + y1 * x2) - S * ((x1 * y2 + y1 * x2) / S)) * (D1 * D2) := by grind
    rw [hId]
    have ht1 : intAbs ((S * A1 - x1 * D1) * (S * C2)) ≤ (r1 * D1) * (S * D2) := by
      rw [intAbs_mul, intAbs_mul, hSAbs]
      exact int_mul_le_mul_nonneg (intAbs_nonneg _) (Int.mul_nonneg (Int.le_of_lt hSpos) (intAbs_nonneg _))
        hx1 (Int.mul_le_mul_of_nonneg_left hC2le (Int.le_of_lt hSpos))
    have ht2 : intAbs ((x1 * D1) * (S * C2 - y2 * D2)) ≤ (intAbs x1 * D1) * (r2 * D2) := by
      rw [intAbs_mul, intAbs_mul, hD1Abs]
      exact Int.mul_le_mul_of_nonneg_left hy2 (Int.mul_nonneg (intAbs_nonneg _) hD1)
    have ht3 : intAbs ((S * C1 - y1 * D1) * (S * A2)) ≤ (r1 * D1) * (S * D2) := by
      rw [intAbs_mul, intAbs_mul, hSAbs]
      exact int_mul_le_mul_nonneg (intAbs_nonneg _) (Int.mul_nonneg (Int.le_of_lt hSpos) (intAbs_nonneg _))
        hy1 (Int.mul_le_mul_of_nonneg_left hA2le (Int.le_of_lt hSpos))
    have ht4 : intAbs ((y1 * D1) * (S * A2 - x2 * D2)) ≤ (intAbs y1 * D1) * (r2 * D2) := by
      rw [intAbs_mul, intAbs_mul, hD1Abs]
      exact Int.mul_le_mul_of_nonneg_left hx2 (Int.mul_nonneg (intAbs_nonneg _) hD1)
    have ht5 : intAbs (((x1 * y2 + y1 * x2) - S * ((x1 * y2 + y1 * x2) / S)) * (D1 * D2)) ≤ S * (D1 * D2) := by
      rw [intAbs_mul, hD12Abs]
      exact Int.mul_le_mul_of_nonneg_right (hRemBound _) (Int.mul_nonneg hD1 hD2)
    have hT1 := intAbs_add_le
      (((S * A1 - x1 * D1) * (S * C2) + (x1 * D1) * (S * C2 - y2 * D2)) +
       ((S * C1 - y1 * D1) * (S * A2) + (y1 * D1) * (S * A2 - x2 * D2)))
      (((x1 * y2 + y1 * x2) - S * ((x1 * y2 + y1 * x2) / S)) * (D1 * D2))
    have hT2 := intAbs_add_le
      ((S * A1 - x1 * D1) * (S * C2) + (x1 * D1) * (S * C2 - y2 * D2))
      ((S * C1 - y1 * D1) * (S * A2) + (y1 * D1) * (S * A2 - x2 * D2))
    have hT3 := intAbs_add_le ((S * A1 - x1 * D1) * (S * C2)) ((x1 * D1) * (S * C2 - y2 * D2))
    have hT4 := intAbs_add_le ((S * C1 - y1 * D1) * (S * A2)) ((y1 * D1) * (S * A2 - x2 * D2))
    omega

/-- Structural binary-bit accumulator `acc ↦ 2*acc (+ base)`. -/
def powMulAcc (base : Nat) (acc : Nat) : List Bool → Nat
  | [] => acc
  | false :: bs => powMulAcc base (acc + acc) bs
  | true :: bs => powMulAcc base (acc + acc + base) bs

/-- Structural binary-bit ball exponentiation matching `powMulAcc`. -/
def cballPowAcc (S : Int) (bBase : ComplexBall) (acc : ComplexBall) : List Bool → ComplexBall
  | [] => acc
  | false :: bs => cballPowAcc S bBase (cballMul S acc acc) bs
  | true :: bs => cballPowAcc S bBase (cballMul S (cballMul S acc acc) bBase) bs

theorem cballPowAcc_valid (S : Int) (hS : 0 < S) (base : Nat) (bBase : ComplexBall)
    (hBase : BallValid S base bBase) :
    ∀ (bs : List Bool) (acc : Nat) (bAcc : ComplexBall),
      BallValid S acc bAcc →
      BallValid S (powMulAcc base acc bs) (cballPowAcc S bBase bAcc bs)
  | [], _, _, hAcc => hAcc
  | false :: bs, acc, bAcc, hAcc =>
      cballPowAcc_valid S hS base bBase hBase bs (acc + acc) (cballMul S bAcc bAcc)
        (cballMul_valid S hS hAcc hAcc)
  | true :: bs, acc, bAcc, hAcc =>
      cballPowAcc_valid S hS base bBase hBase bs (acc + acc + base)
        (cballMul S (cballMul S bAcc bAcc) bBase)
        (cballMul_valid S hS (cballMul_valid S hS hAcc hAcc) hBase)

theorem powMulAcc_scale (L : Nat) : ∀ (bs : List Bool) (k : Nat),
    powMulAcc L (k * L) bs = powMulAcc 1 k bs * L
  | [], k => rfl
  | false :: bs, k => by
      simp only [powMulAcc]
      have h : k * L + k * L = (k + k) * L := by grind
      rw [h, powMulAcc_scale L bs (k + k)]
  | true :: bs, k => by
      simp only [powMulAcc]
      have h : k * L + k * L + L = (k + k + 1) * L := by grind
      rw [h, powMulAcc_scale L bs (k + k + 1)]

theorem powMulAcc_pos : ∀ (bs : List Bool) (k : Nat), 1 ≤ k → 1 ≤ powMulAcc 1 k bs
  | [], k, hk => hk
  | false :: bs, k, hk => powMulAcc_pos bs (k + k) (by omega)
  | true :: bs, k, hk => powMulAcc_pos bs (k + k + 1) (by omega)

theorem wBaseBall_valid_of_scale (S : Int) (hS : 0 < S)
    (hRem7 : intAbs (-7 * S - ((-7 * S) / 25) * 25) ≤ 25)
    (hRem24 : intAbs (24 * S - ((24 * S) / 25) * 25) ≤ 25) :
    BallValid S 1 (wBaseBall S) := by
  have _ := hS
  simp only [BallValid, wBaseBall, gPow, pow25]
  refine ⟨by omega, ?_, ?_⟩
  · have h1 : S * (-7 * 1 - 24 * 0) - -7 * S / 25 * (25 : Int) ^ 1 = -7 * S - ((-7 * S) / 25) * 25 := by grind
    rw [h1]; exact hRem7
  · have h2 : S * (24 * 1 - 7 * 0) - 24 * S / 25 * (25 : Int) ^ 1 = 24 * S - ((24 * S) / 25) * 25 := by grind
    rw [h2]; exact hRem24

theorem unitKick_neg_of_conjugate_ball (S : Int) (hS : 0 < S) (n : Nat) (b : ComplexBall)
    (hv : BallValid S n b)
    (hCyNeg : b.2.1 + b.2.2 < 0)
    (hConj : 25 * (n : Int) * (-b.2.1 + b.2.2) < S + b.1 - b.2.2) :
    unitKickCF n < 0 := by
  obtain ⟨hxLo, _⟩ := ball_x_bounds hv
  obtain ⟨hyLo, hyHi⟩ := ball_y_bounds hv
  have hD : 0 < pow25 n := pow25_pos n
  have hCn : (gPow n).2 < 0 := by
    have h1 : S * (gPow n).2 < 0 := by
      have h2 : (b.2.1 + b.2.2) * pow25 n < 0 * pow25 n := Int.mul_lt_mul_of_pos_right hCyNeg hD
      omega
    by_cases hc : (gPow n).2 < 0
    · exact hc
    · have hge : 0 ≤ S * (gPow n).2 := Int.mul_nonneg (Int.le_of_lt hS) (by omega)
      omega
  have hSinHi : S * (-(gPow n).2) ≤ (-b.2.1 + b.2.2) * pow25 n := by grind
  have hN0 : 0 ≤ 25 * (n : Int) := by omega
  have hLhs : S * (25 * (n : Int) * (-(gPow n).2)) ≤ (25 * (n : Int) * (-b.2.1 + b.2.2)) * pow25 n := by
    have hm := Int.mul_le_mul_of_nonneg_left hSinHi hN0
    grind
  have hMid : (25 * (n : Int) * (-b.2.1 + b.2.2)) * pow25 n < (S + b.1 - b.2.2) * pow25 n :=
    Int.mul_lt_mul_of_pos_right hConj hD
  have hRhs : (S + b.1 - b.2.2) * pow25 n ≤ S * (pow25 n + (gPow n).1) := by grind
  have hComb : (25 * (n : Int) * (-(gPow n).2)) * S < (pow25 n + (gPow n).1) * S := by grind
  have hSin : 25 * (n : Int) * (-(gPow n).2) < pow25 n + (gPow n).1 :=
    int_cancel_pos_right hS hComb
  have hAn : 0 < pow25 n + (gPow n).1 := by
    have hPosL : 0 ≤ 25 * (n : Int) * (-(gPow n).2) := Int.mul_nonneg hN0 (by omega)
    omega
  exact unitKick_neg_of_conjugate_lt hAn hCn hSin

/-! ## 4. Stern–Brocot Unit-Circle Record-Holder Invariant (`SBValid U L`) -/

def SBValid (U L : Nat) : Prop :=
  1 ≤ U ∧ 1 ≤ L ∧
  0 < (gPow U).1 ∧ (gPow U).2 < 0 ∧
  0 < (gPow L).1 ∧ 0 < (gPow L).2 ∧
  (∀ m : Nat, 1 ≤ m → m < U + L → 0 ≤ (gPow m).1 →
    ((gPow m).2 < 0 → (-(gPow U).2) * pow25 m ≤ (-(gPow m).2) * pow25 U) ∧
    (0 < (gPow m).2 → (gPow L).2 * pow25 m ≤ (gPow m).2 * pow25 L)) ∧
  (∀ m : Nat, 1 ≤ m → m < U → 0 ≤ (gPow m).1 → (gPow m).2 < 0 →
    (gPow L).2 * pow25 m < (-(gPow m).2) * pow25 L) ∧
  (∀ m : Nat, 1 ≤ m → m < L → 0 ≤ (gPow m).1 → 0 < (gPow m).2 →
    (-(gPow U).2) * pow25 m < (gPow m).2 * pow25 U)

def PosBelow (M : Nat) : Prop :=
  ∀ n : Nat, 1 ≤ n → n < M → 0 < unitKickCF n

theorem sb_step_upper {U L : Nat} (hSB : SBValid U L)
    (hCmp : (gPow L).2 * pow25 U < (-(gPow U).2) * pow25 L) :
    SBValid (U + L) L := by
  obtain ⟨hU1, hL1, hAU, hCU, hAL, hCL, hMain, _, hLowStrict⟩ := hSB
  have hDU : 0 < pow25 U := pow25_pos U
  have hDL : 0 < pow25 L := pow25_pos L
  have hDUL : pow25 (U + L) = pow25 U * pow25 L := pow25_add U L
  have hGUL := gPow_add U L
  have hAbsL : intAbs (gPow L).2 = (gPow L).2 := by unfold intAbs; split <;> omega
  have hAbsU : intAbs (gPow U).2 = -(gPow U).2 := by unfold intAbs; split <;> omega
  have hCosCmp : (gPow U).1 * pow25 L < (gPow L).1 * pow25 U := by
    have hSin : intAbs (gPow L).2 * pow25 U < intAbs (gPow U).2 * pow25 L := by
      rw [hAbsL, hAbsU]; exact hCmp
    exact (cos_lt_iff_sin_gt (Int.le_of_lt hAL) (Int.le_of_lt hAU)).mp hSin
  have hAUL : 0 < (gPow (U + L)).1 := by
    rw [hGUL]; dsimp only
    have hp1 : 0 < (gPow U).1 * (gPow L).1 := Int.mul_pos hAU hAL
    have hp2 : 0 < (-(gPow U).2) * (gPow L).2 := Int.mul_pos (by omega) hCL
    grind
  have hCUL : (gPow (U + L)).2 < 0 := by
    rw [hGUL]; dsimp only
    have hProd : ((gPow U).1 * (gPow L).2) * (pow25 U * pow25 L) <
        ((-(gPow U).2) * (gPow L).1) * (pow25 U * pow25 L) := by
      have hm := int_mul_lt_mul_pos (Int.mul_nonneg (Int.le_of_lt hAU) (Int.le_of_lt hDL))
        (Int.mul_pos hCL hDU) hCosCmp (Int.le_of_lt hCmp)
      grind
    have hLt := int_cancel_pos_right (Int.mul_pos hDU hDL) hProd
    grind
  have hShrink : (-(gPow (U + L)).2) * pow25 U < (-(gPow U).2) * pow25 (U + L) := by
    rw [hGUL, hDUL]; dsimp only
    obtain ⟨hALle, _⟩ := gPow_comp_le L
    have hALhi : (gPow L).1 ≤ pow25 L := by unfold intAbs at hALle; split at hALle <;> omega
    have h1 : (-(gPow U).2) * (gPow L).1 ≤ (-(gPow U).2) * pow25 L :=
      Int.mul_le_mul_of_nonneg_left hALhi (by omega)
    have h2 : 0 < (gPow U).1 * (gPow L).2 := Int.mul_pos hAU hCL
    have h3 : (-(gPow U).2) * (gPow L).1 - (gPow U).1 * (gPow L).2 < (-(gPow U).2) * pow25 L := by omega
    have h4 := Int.mul_lt_mul_of_pos_right h3 hDU
    grind
  have hNewUpStrict : ∀ m : Nat, 1 ≤ m → m < U + L → 0 ≤ (gPow m).1 → (gPow m).2 < 0 →
      (gPow L).2 * pow25 m < (-(gPow m).2) * pow25 L := by
    intro m hm1 hmLt hAm hCm
    have h1 := (hMain m hm1 hmLt hAm).1 hCm
    have hDm : 0 < pow25 m := pow25_pos m
    have hP1 : ((gPow L).2 * pow25 m) * pow25 U < ((-(gPow U).2) * pow25 L) * pow25 m := by
      have hm := Int.mul_lt_mul_of_pos_right hCmp hDm
      grind
    have hP2 : ((-(gPow U).2) * pow25 m) * pow25 L ≤ ((-(gPow m).2) * pow25 U) * pow25 L :=
      Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt hDL)
    have hComb : ((gPow L).2 * pow25 m) * pow25 U < ((-(gPow m).2) * pow25 L) * pow25 U := by grind
    exact int_cancel_pos_right hDU hComb
  have hNewLowStrict : ∀ m : Nat, 1 ≤ m → m < L → 0 ≤ (gPow m).1 → 0 < (gPow m).2 →
      (-(gPow (U + L)).2) * pow25 m < (gPow m).2 * pow25 (U + L) := by
    intro m hm1 hmLt hAm hCm
    have h1 := hLowStrict m hm1 hmLt hAm hCm
    have hDm : 0 < pow25 m := pow25_pos m
    have hP1 : ((-(gPow (U + L)).2) * pow25 m) * pow25 U < ((-(gPow U).2) * pow25 (U + L)) * pow25 m := by
      have hm := Int.mul_lt_mul_of_pos_right hShrink hDm
      grind
    have hP2 : ((-(gPow U).2) * pow25 m) * pow25 (U + L) < ((gPow m).2 * pow25 U) * pow25 (U + L) :=
      Int.mul_lt_mul_of_pos_right h1 (pow25_pos (U + L))
    have hComb : ((-(gPow (U + L)).2) * pow25 m) * pow25 U < ((gPow m).2 * pow25 (U + L)) * pow25 U := by grind
    exact int_cancel_pos_right hDU hComb
  refine ⟨by omega, hL1, hAUL, hCUL, hAL, hCL, ?_, hNewUpStrict, hNewLowStrict⟩
  intro m hm1 hmLt hAm
  have hDm : 0 < pow25 m := pow25_pos m
  constructor
  · intro hCm
    by_cases hLtUL : m < U + L
    · have h1 := (hMain m hm1 hLtUL hAm).1 hCm
      have hP1 : ((-(gPow (U + L)).2) * pow25 m) * pow25 U < ((-(gPow U).2) * pow25 (U + L)) * pow25 m := by
        have hm := Int.mul_lt_mul_of_pos_right hShrink hDm
        grind
      have hP2 : ((-(gPow U).2) * pow25 m) * pow25 (U + L) ≤ ((-(gPow m).2) * pow25 U) * pow25 (U + L) :=
        Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt (pow25_pos (U + L)))
      have hComb : ((-(gPow (U + L)).2) * pow25 m) * pow25 U ≤ ((-(gPow m).2) * pow25 (U + L)) * pow25 U := by grind
      exact int_cancel_le_pos_right hDU hComb
    · by_cases hEq : m = U + L
      · subst hEq; omega
      · have hGt : U + L < m := by omega
        let k := m - (U + L)
        have hk1 : 1 ≤ k := by omega
        have hkLt : k < L := by omega
        by_cases hGoal : (-(gPow (U + L)).2) * pow25 m ≤ (-(gPow m).2) * pow25 (U + L)
        · exact hGoal
        · have hBad : (-(gPow m).2) * pow25 (U + L) < (-(gPow (U + L)).2) * pow25 m := by omega
          have hCosBad : (gPow (U + L)).1 * pow25 m < (gPow m).1 * pow25 (U + L) := by
            apply (cos_lt_iff_sin_gt hAm (Int.le_of_lt hAUL)).mp
            have ha1 : intAbs (gPow m).2 = -(gPow m).2 := by unfold intAbs; split <;> omega
            have ha2 : intAbs (gPow (U + L)).2 = -(gPow (U + L)).2 := by unfold intAbs; split <;> omega
            rw [ha1, ha2]; exact hBad
          obtain ⟨hSubA, hSubC⟩ := gPow_sub (Nat.le_of_lt hGt)
          have hDULpos : 0 < pow25 (U + L) := pow25_pos (U + L)
          have hDUL2 : 0 < (pow25 (U + L)) ^ 2 := by
            have h2 : (pow25 (U + L)) ^ 2 = pow25 (U + L) * pow25 (U + L) := by grind
            rw [h2]; exact Int.mul_pos hDULpos hDULpos
          have hAk : 0 ≤ (gPow k).1 := by
            have hR : 0 < (gPow m).1 * (gPow (U + L)).1 + (gPow m).2 * (gPow (U + L)).2 := by
              have hp1 : 0 ≤ (gPow m).1 * (gPow (U + L)).1 := Int.mul_nonneg hAm (Int.le_of_lt hAUL)
              have hp2 : 0 < (-(gPow m).2) * (-(gPow (U + L)).2) := Int.mul_pos (by omega) (by omega)
              grind
            have hL : 0 < (gPow k).1 * (pow25 (U + L)) ^ 2 := by dsimp [k]; rw [hSubA]; exact hR
            by_cases hak : 0 ≤ (gPow k).1
            · exact hak
            · have hneg : (gPow k).1 * (pow25 (U + L)) ^ 2 ≤ 0 :=
                Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (Int.le_of_lt hDUL2)
              omega
          have hCk : 0 < (gPow k).2 := by
            have hProd : ((-(gPow m).2) * (gPow (U + L)).1) * (pow25 (U + L) * pow25 m) <
                ((gPow m).1 * (-(gPow (U + L)).2)) * (pow25 (U + L) * pow25 m) := by
              have hm := int_mul_lt_mul_pos
                (Int.mul_nonneg (by omega) (Int.le_of_lt hDULpos))
                (Int.mul_pos hAUL hDm) hBad (Int.le_of_lt hCosBad)
              grind
            have hLt := int_cancel_pos_right (Int.mul_pos hDULpos hDm) hProd
            have hL : 0 < (gPow k).2 * (pow25 (U + L)) ^ 2 := by dsimp [k]; rw [hSubC]; grind
            by_cases hck : 0 < (gPow k).2
            · exact hck
            · have hle : (gPow k).2 * (pow25 (U + L)) ^ 2 ≤ 0 :=
                Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (Int.le_of_lt hDUL2)
              omega
          have hDmEq : pow25 m = pow25 k * pow25 (U + L) := by
            have hmEq : k + (U + L) = m := Nat.sub_add_cancel (Nat.le_of_lt hGt)
            have hp := pow25_add k (U + L)
            rw [hmEq] at hp; exact hp
          obtain ⟨hAmLe, _⟩ := gPow_comp_le m
          have hAmHi : (gPow m).1 ≤ pow25 m := by unfold intAbs at hAmLe; split at hAmLe <;> omega
          have hCkUpper : (gPow k).2 * (pow25 (U + L)) ^ 2 < (-(gPow (U + L)).2) * pow25 m := by
            dsimp [k]; rw [hSubC]
            have h1 : (gPow m).1 * (-(gPow (U + L)).2) ≤ pow25 m * (-(gPow (U + L)).2) :=
              Int.mul_le_mul_of_nonneg_right hAmHi (by omega)
            have h2 : 0 < (-(gPow m).2) * (gPow (U + L)).1 := Int.mul_pos (by omega) hAUL
            grind
          have hCkLt : (gPow k).2 * pow25 (U + L) < (-(gPow (U + L)).2) * pow25 k := by
            rw [hDmEq] at hCkUpper
            have h3 : ((gPow k).2 * pow25 (U + L)) * pow25 (U + L) <
                ((-(gPow (U + L)).2) * pow25 k) * pow25 (U + L) := by grind
            exact int_cancel_pos_right hDULpos h3
          have hContra := hNewLowStrict k hk1 hkLt hAk hCk
          omega
  · intro hCm
    by_cases hLtUL : m < U + L
    · exact (hMain m hm1 hLtUL hAm).2 hCm
    · have hGe : L ≤ m := by omega
      let k := m - L
      have hk1 : 1 ≤ k := by omega
      have hkLt : k < U + L := by omega
      by_cases hGoal : (gPow L).2 * pow25 m ≤ (gPow m).2 * pow25 L
      · exact hGoal
      · have hBad : (gPow m).2 * pow25 L < (gPow L).2 * pow25 m := by omega
        have hCosBad : (gPow L).1 * pow25 m < (gPow m).1 * pow25 L := by
          apply (cos_lt_iff_sin_gt hAm (Int.le_of_lt hAL)).mp
          have ha1 : intAbs (gPow m).2 = (gPow m).2 := by unfold intAbs; split <;> omega
          have ha2 : intAbs (gPow L).2 = (gPow L).2 := by unfold intAbs; split <;> omega
          rw [ha1, ha2]; exact hBad
        obtain ⟨hSubA, hSubC⟩ := gPow_sub hGe
        have hDL2 : 0 < (pow25 L) ^ 2 := by
          have h2 : (pow25 L) ^ 2 = pow25 L * pow25 L := by grind
          rw [h2]; exact Int.mul_pos hDL hDL
        have hAk : 0 ≤ (gPow k).1 := by
          have hR : 0 < (gPow m).1 * (gPow L).1 + (gPow m).2 * (gPow L).2 := by
            have hp1 : 0 ≤ (gPow m).1 * (gPow L).1 := Int.mul_nonneg hAm (Int.le_of_lt hAL)
            have hp2 : 0 < (gPow m).2 * (gPow L).2 := Int.mul_pos hCm hCL
            omega
          have hL : 0 < (gPow k).1 * (pow25 L) ^ 2 := by dsimp [k]; rw [hSubA]; exact hR
          by_cases hak : 0 ≤ (gPow k).1
          · exact hak
          · have hneg : (gPow k).1 * (pow25 L) ^ 2 ≤ 0 :=
              Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (Int.le_of_lt hDL2)
            omega
        have hCk : (gPow k).2 < 0 := by
          have hProd : ((gPow m).2 * (gPow L).1) * (pow25 L * pow25 m) <
              ((gPow m).1 * (gPow L).2) * (pow25 L * pow25 m) := by
            have hm := int_mul_lt_mul_pos
              (Int.mul_nonneg (Int.le_of_lt hCm) (Int.le_of_lt hDL))
              (Int.mul_pos hAL hDm) hBad (Int.le_of_lt hCosBad)
            grind
          have hLt := int_cancel_pos_right (Int.mul_pos hDL hDm) hProd
          have hL : (gPow k).2 * (pow25 L) ^ 2 < 0 := by dsimp [k]; rw [hSubC]; omega
          by_cases hck : (gPow k).2 < 0
          · exact hck
          · have hge : 0 ≤ (gPow k).2 * (pow25 L) ^ 2 :=
              Int.mul_nonneg (by omega) (Int.le_of_lt hDL2)
            omega
        have hDmEq : pow25 m = pow25 k * pow25 L := by
          have hmEq : k + L = m := Nat.sub_add_cancel hGe
          have hp := pow25_add k L
          rw [hmEq] at hp; exact hp
        obtain ⟨hAmLe, _⟩ := gPow_comp_le m
        have hAmHi : (gPow m).1 ≤ pow25 m := by unfold intAbs at hAmLe; split at hAmLe <;> omega
        have hCkUpper : (-(gPow k).2) * (pow25 L) ^ 2 < (gPow L).2 * pow25 m := by
          have hNegSub : (-(gPow k).2) * (pow25 L) ^ 2 = (gPow m).1 * (gPow L).2 - (gPow m).2 * (gPow L).1 := by
            dsimp [k]; grind
          rw [hNegSub]
          have h1 : (gPow m).1 * (gPow L).2 ≤ pow25 m * (gPow L).2 :=
            Int.mul_le_mul_of_nonneg_right hAmHi (Int.le_of_lt hCL)
          have h2 : 0 < (gPow m).2 * (gPow L).1 := Int.mul_pos hCm hAL
          grind
        have hCkLt : (-(gPow k).2) * pow25 L < (gPow L).2 * pow25 k := by
          rw [hDmEq] at hCkUpper
          have h3 : ((-(gPow k).2) * pow25 L) * pow25 L < ((gPow L).2 * pow25 k) * pow25 L := by grind
          exact int_cancel_pos_right hDL h3
        have hContra := hNewUpStrict k hk1 hkLt hAk hCk
        omega

theorem sb_step_lower {U L : Nat} (hSB : SBValid U L)
    (hCmp : (-(gPow U).2) * pow25 L < (gPow L).2 * pow25 U) :
    SBValid U (L + U) := by
  obtain ⟨hU1, hL1, hAU, hCU, hAL, hCL, hMain, hUpStrict, _⟩ := hSB
  have hDU : 0 < pow25 U := pow25_pos U
  have hDL : 0 < pow25 L := pow25_pos L
  have hDLU : pow25 (L + U) = pow25 L * pow25 U := pow25_add L U
  have hGLU := gPow_add L U
  have hAbsU : intAbs (gPow U).2 = -(gPow U).2 := by unfold intAbs; split <;> omega
  have hAbsL : intAbs (gPow L).2 = (gPow L).2 := by unfold intAbs; split <;> omega
  have hCosCmp : (gPow L).1 * pow25 U < (gPow U).1 * pow25 L := by
    have hSin : intAbs (gPow U).2 * pow25 L < intAbs (gPow L).2 * pow25 U := by
      rw [hAbsU, hAbsL]; exact hCmp
    exact (cos_lt_iff_sin_gt (Int.le_of_lt hAU) (Int.le_of_lt hAL)).mp hSin
  have hALU : 0 < (gPow (L + U)).1 := by
    rw [hGLU]; dsimp only
    have hp1 : 0 < (gPow L).1 * (gPow U).1 := Int.mul_pos hAL hAU
    have hp2 : 0 < (gPow L).2 * (-(gPow U).2) := Int.mul_pos hCL (by omega)
    grind
  have hCLU : 0 < (gPow (L + U)).2 := by
    rw [hGLU]; dsimp only
    have hProd : ((gPow L).1 * (-(gPow U).2)) * (pow25 L * pow25 U) <
        ((gPow L).2 * (gPow U).1) * (pow25 L * pow25 U) := by
      have hm := int_mul_lt_mul_pos (Int.mul_nonneg (Int.le_of_lt hAL) (Int.le_of_lt hDU))
        (Int.mul_pos (by omega) hDL) hCosCmp (Int.le_of_lt hCmp)
      grind
    have hLt := int_cancel_pos_right (Int.mul_pos hDL hDU) hProd
    grind
  have hShrink : (gPow (L + U)).2 * pow25 L < (gPow L).2 * pow25 (L + U) := by
    rw [hGLU, hDLU]; dsimp only
    obtain ⟨hAUle, _⟩ := gPow_comp_le U
    have hAUhi : (gPow U).1 ≤ pow25 U := by unfold intAbs at hAUle; split at hAUle <;> omega
    have h1 : (gPow L).2 * (gPow U).1 ≤ (gPow L).2 * pow25 U :=
      Int.mul_le_mul_of_nonneg_left hAUhi (Int.le_of_lt hCL)
    have h2 : 0 < (gPow L).1 * (-(gPow U).2) := Int.mul_pos hAL (by omega)
    have h3 : (gPow L).1 * (gPow U).2 + (gPow L).2 * (gPow U).1 < (gPow L).2 * pow25 U := by grind
    have h4 := Int.mul_lt_mul_of_pos_right h3 hDL
    grind
  have hNewLowStrict : ∀ m : Nat, 1 ≤ m → m < L + U → 0 ≤ (gPow m).1 → 0 < (gPow m).2 →
      (-(gPow U).2) * pow25 m < (gPow m).2 * pow25 U := by
    intro m hm1 hmLt hAm hCm
    have hmLt' : m < U + L := by omega
    have h1 := (hMain m hm1 hmLt' hAm).2 hCm
    have hDm : 0 < pow25 m := pow25_pos m
    have hP1 : ((-(gPow U).2) * pow25 m) * pow25 L < ((gPow L).2 * pow25 U) * pow25 m := by
      have hm := Int.mul_lt_mul_of_pos_right hCmp hDm
      grind
    have hP2 : ((gPow L).2 * pow25 m) * pow25 U ≤ ((gPow m).2 * pow25 L) * pow25 U :=
      Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt hDU)
    have hComb : ((-(gPow U).2) * pow25 m) * pow25 L < ((gPow m).2 * pow25 U) * pow25 L := by grind
    exact int_cancel_pos_right hDL hComb
  have hNewUpStrict : ∀ m : Nat, 1 ≤ m → m < U → 0 ≤ (gPow m).1 → (gPow m).2 < 0 →
      (gPow (L + U)).2 * pow25 m < (-(gPow m).2) * pow25 (L + U) := by
    intro m hm1 hmLt hAm hCm
    have h1 := hUpStrict m hm1 hmLt hAm hCm
    have hDm : 0 < pow25 m := pow25_pos m
    have hP1 : ((gPow (L + U)).2 * pow25 m) * pow25 L < ((gPow L).2 * pow25 (L + U)) * pow25 m := by
      have hm := Int.mul_lt_mul_of_pos_right hShrink hDm
      grind
    have hP2 : ((gPow L).2 * pow25 m) * pow25 (L + U) < ((-(gPow m).2) * pow25 L) * pow25 (L + U) :=
      Int.mul_lt_mul_of_pos_right h1 (pow25_pos (L + U))
    have hComb : ((gPow (L + U)).2 * pow25 m) * pow25 L < ((-(gPow m).2) * pow25 (L + U)) * pow25 L := by grind
    exact int_cancel_pos_right hDL hComb
  refine ⟨hU1, by omega, hAU, hCU, hALU, hCLU, ?_, hNewUpStrict, hNewLowStrict⟩
  intro m hm1 hmLt hAm
  have hDm : 0 < pow25 m := pow25_pos m
  constructor
  · intro hCm
    by_cases hLtUL : m < U + L
    · exact (hMain m hm1 hLtUL hAm).1 hCm
    · have hGe : U ≤ m := by omega
      let k := m - U
      have hk1 : 1 ≤ k := by omega
      have hkLt : k < L + U := by omega
      by_cases hGoal : (-(gPow U).2) * pow25 m ≤ (-(gPow m).2) * pow25 U
      · exact hGoal
      · have hBad : (-(gPow m).2) * pow25 U < (-(gPow U).2) * pow25 m := by omega
        have hCosBad : (gPow U).1 * pow25 m < (gPow m).1 * pow25 U := by
          apply (cos_lt_iff_sin_gt hAm (Int.le_of_lt hAU)).mp
          have ha1 : intAbs (gPow m).2 = -(gPow m).2 := by unfold intAbs; split <;> omega
          have ha2 : intAbs (gPow U).2 = -(gPow U).2 := by unfold intAbs; split <;> omega
          rw [ha1, ha2]; exact hBad
        obtain ⟨hSubA, hSubC⟩ := gPow_sub hGe
        have hDU2 : 0 < (pow25 U) ^ 2 := by
          have h2 : (pow25 U) ^ 2 = pow25 U * pow25 U := by grind
          rw [h2]; exact Int.mul_pos hDU hDU
        have hAk : 0 ≤ (gPow k).1 := by
          have hR : 0 < (gPow m).1 * (gPow U).1 + (gPow m).2 * (gPow U).2 := by
            have hp1 : 0 ≤ (gPow m).1 * (gPow U).1 := Int.mul_nonneg hAm (Int.le_of_lt hAU)
            have hp2 : 0 < (-(gPow m).2) * (-(gPow U).2) := Int.mul_pos (by omega) (by omega)
            grind
          have hL : 0 < (gPow k).1 * (pow25 U) ^ 2 := by dsimp [k]; rw [hSubA]; exact hR
          by_cases hak : 0 ≤ (gPow k).1
          · exact hak
          · have hneg : (gPow k).1 * (pow25 U) ^ 2 ≤ 0 :=
              Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (Int.le_of_lt hDU2)
            omega
        have hCk : 0 < (gPow k).2 := by
          have hProd : ((-(gPow m).2) * (gPow U).1) * (pow25 U * pow25 m) <
              ((gPow m).1 * (-(gPow U).2)) * (pow25 U * pow25 m) := by
            have hm := int_mul_lt_mul_pos
              (Int.mul_nonneg (by omega) (Int.le_of_lt hDU))
              (Int.mul_pos hAU hDm) hBad (Int.le_of_lt hCosBad)
            grind
          have hLt := int_cancel_pos_right (Int.mul_pos hDU hDm) hProd
          have hL : 0 < (gPow k).2 * (pow25 U) ^ 2 := by dsimp [k]; rw [hSubC]; grind
          by_cases hck : 0 < (gPow k).2
          · exact hck
          · have hle : (gPow k).2 * (pow25 U) ^ 2 ≤ 0 :=
              Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (Int.le_of_lt hDU2)
            omega
        have hDmEq : pow25 m = pow25 k * pow25 U := by
          have hmEq : k + U = m := Nat.sub_add_cancel hGe
          have hp := pow25_add k U
          rw [hmEq] at hp; exact hp
        obtain ⟨hAmLe, _⟩ := gPow_comp_le m
        have hAmHi : (gPow m).1 ≤ pow25 m := by unfold intAbs at hAmLe; split at hAmLe <;> omega
        have hCkUpper : (gPow k).2 * (pow25 U) ^ 2 < (-(gPow U).2) * pow25 m := by
          dsimp [k]; rw [hSubC]
          have h1 : (gPow m).1 * (-(gPow U).2) ≤ pow25 m * (-(gPow U).2) :=
            Int.mul_le_mul_of_nonneg_right hAmHi (by omega)
          have h2 : 0 < (-(gPow m).2) * (gPow U).1 := Int.mul_pos (by omega) hAU
          grind
        have hCkLt : (gPow k).2 * pow25 U < (-(gPow U).2) * pow25 k := by
          rw [hDmEq] at hCkUpper
          have h3 : ((gPow k).2 * pow25 U) * pow25 U < ((-(gPow U).2) * pow25 k) * pow25 U := by grind
          exact int_cancel_pos_right hDU h3
        have hContra := hNewLowStrict k hk1 hkLt hAk hCk
        omega
  · intro hCm
    by_cases hLtUL : m < U + L
    · have h1 := (hMain m hm1 hLtUL hAm).2 hCm
      have hP1 : ((gPow (L + U)).2 * pow25 m) * pow25 L < ((gPow L).2 * pow25 (L + U)) * pow25 m := by
        have hm := Int.mul_lt_mul_of_pos_right hShrink hDm
        grind
      have hP2 : ((gPow L).2 * pow25 m) * pow25 (L + U) ≤ ((gPow m).2 * pow25 L) * pow25 (L + U) :=
        Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt (pow25_pos (L + U)))
      have hComb : ((gPow (L + U)).2 * pow25 m) * pow25 L ≤ ((gPow m).2 * pow25 (L + U)) * pow25 L := by grind
      exact int_cancel_le_pos_right hDL hComb
    · by_cases hEq : m = L + U
      · subst hEq; omega
      · have hGt : L + U < m := by omega
        let k := m - (L + U)
        have hk1 : 1 ≤ k := by omega
        have hkLt : k < U := by omega
        by_cases hGoal : (gPow (L + U)).2 * pow25 m ≤ (gPow m).2 * pow25 (L + U)
        · exact hGoal
        · have hBad : (gPow m).2 * pow25 (L + U) < (gPow (L + U)).2 * pow25 m := by omega
          have hCosBad : (gPow (L + U)).1 * pow25 m < (gPow m).1 * pow25 (L + U) := by
            apply (cos_lt_iff_sin_gt hAm (Int.le_of_lt hALU)).mp
            have ha1 : intAbs (gPow m).2 = (gPow m).2 := by unfold intAbs; split <;> omega
            have ha2 : intAbs (gPow (L + U)).2 = (gPow (L + U)).2 := by unfold intAbs; split <;> omega
            rw [ha1, ha2]; exact hBad
          obtain ⟨hSubA, hSubC⟩ := gPow_sub (Nat.le_of_lt hGt)
          have hDLUpos : 0 < pow25 (L + U) := pow25_pos (L + U)
          have hDLU2 : 0 < (pow25 (L + U)) ^ 2 := by
            have h2 : (pow25 (L + U)) ^ 2 = pow25 (L + U) * pow25 (L + U) := by grind
            rw [h2]; exact Int.mul_pos hDLUpos hDLUpos
          have hAk : 0 ≤ (gPow k).1 := by
            have hR : 0 < (gPow m).1 * (gPow (L + U)).1 + (gPow m).2 * (gPow (L + U)).2 := by
              have hp1 : 0 ≤ (gPow m).1 * (gPow (L + U)).1 := Int.mul_nonneg hAm (Int.le_of_lt hALU)
              have hp2 : 0 < (gPow m).2 * (gPow (L + U)).2 := Int.mul_pos hCm hCLU
              omega
            have hL : 0 < (gPow k).1 * (pow25 (L + U)) ^ 2 := by dsimp [k]; rw [hSubA]; exact hR
            by_cases hak : 0 ≤ (gPow k).1
            · exact hak
            · have hneg : (gPow k).1 * (pow25 (L + U)) ^ 2 ≤ 0 :=
                Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (Int.le_of_lt hDLU2)
              omega
          have hCk : (gPow k).2 < 0 := by
            have hProd : ((gPow m).2 * (gPow (L + U)).1) * (pow25 (L + U) * pow25 m) <
                ((gPow m).1 * (gPow (L + U)).2) * (pow25 (L + U) * pow25 m) := by
              have hm := int_mul_lt_mul_pos
                (Int.mul_nonneg (Int.le_of_lt hCm) (Int.le_of_lt hDLUpos))
                (Int.mul_pos hALU hDm) hBad (Int.le_of_lt hCosBad)
              grind
            have hLt := int_cancel_pos_right (Int.mul_pos hDLUpos hDm) hProd
            have hL : (gPow k).2 * (pow25 (L + U)) ^ 2 < 0 := by dsimp [k]; rw [hSubC]; omega
            by_cases hck : (gPow k).2 < 0
            · exact hck
            · have hge : 0 ≤ (gPow k).2 * (pow25 (L + U)) ^ 2 :=
                Int.mul_nonneg (by omega) (Int.le_of_lt hDLU2)
              omega
          have hDmEq : pow25 m = pow25 k * pow25 (L + U) := by
            have hmEq : k + (L + U) = m := Nat.sub_add_cancel (Nat.le_of_lt hGt)
            have hp := pow25_add k (L + U)
            rw [hmEq] at hp; exact hp
          obtain ⟨hAmLe, _⟩ := gPow_comp_le m
          have hAmHi : (gPow m).1 ≤ pow25 m := by unfold intAbs at hAmLe; split at hAmLe <;> omega
          have hCkUpper : (-(gPow k).2) * (pow25 (L + U)) ^ 2 < (gPow (L + U)).2 * pow25 m := by
            have hNegSub : (-(gPow k).2) * (pow25 (L + U)) ^ 2 =
                (gPow m).1 * (gPow (L + U)).2 - (gPow m).2 * (gPow (L + U)).1 := by
              dsimp [k]; grind
            rw [hNegSub]
            have h1 : (gPow m).1 * (gPow (L + U)).2 ≤ pow25 m * (gPow (L + U)).2 :=
              Int.mul_le_mul_of_nonneg_right hAmHi (Int.le_of_lt hCLU)
            have h2 : 0 < (gPow m).2 * (gPow (L + U)).1 := Int.mul_pos hCm hALU
            grind
          have hCkLt : (-(gPow k).2) * pow25 (L + U) < (gPow (L + U)).2 * pow25 k := by
            rw [hDmEq] at hCkUpper
            have h3 : ((-(gPow k).2) * pow25 (L + U)) * pow25 (L + U) <
                ((gPow (L + U)).2 * pow25 k) * pow25 (L + U) := by grind
            exact int_cancel_pos_right hDLUpos h3
          have hContra := hNewUpStrict k hk1 hkLt hAk hCk
          omega

/-! ## 5. Multi-Step Partial-Quotient Jumps & Executable Chain Verifier -/

theorem d_sub_a_lt_abs_c {e : Nat} (hA : 0 < (gPow e).1) (hCne : (gPow e).2 ≠ 0) :
    pow25 e - (gPow e).1 < intAbs (gPow e).2 := by
  let A := (gPow e).1
  let C := intAbs (gPow e).2
  let D := pow25 e
  have hD : 0 < D := pow25_pos e
  have hCpos : 0 < C := by unfold C intAbs; split <;> omega
  obtain ⟨_, hCle⟩ := gPow_comp_le e
  have hAbsSq : C ^ 2 = (gPow e).2 ^ 2 := by unfold C intAbs; split <;> grind
  have hNorm : A ^ 2 + C ^ 2 = D ^ 2 := by rw [hAbsSq]; exact gPow_norm_sq e
  have hId : (D - A) * (D + A) = C * C := by grind
  have hRhs : C * C < C * (D + A) := by
    have hlt : C < D + A := by dsimp [C] at hCle ⊢; omega
    exact Int.mul_lt_mul_of_pos_left hlt hCpos
  have hComb : (D - A) * (D + A) < C * (D + A) := by omega
  exact int_cancel_pos_right (by omega) hComb

theorem quad1_drift_upper {L N : Nat} (hAL : 0 < (gPow L).1) (hCL : 0 < (gPow L).2)
    (hCN : 0 < (gPow N).2) (hCos0 : (gPow L).1 * pow25 N < (gPow N).1 * pow25 L) :
    ∀ t : Nat, 0 < (gPow L).1 - 2 * (t : Int) * (gPow L).2 →
      0 < (gPow (N + t * L)).2 ∧
      ((gPow L).1 - 2 * (t : Int) * (gPow L).2) * pow25 (N + t * L) <
        (gPow (N + t * L)).1 * pow25 L
  | 0, _ => by
      have hz : N + 0 * L = N := by omega
      rw [hz]
      refine ⟨hCN, ?_⟩
      simpa using hCos0
  | t + 1, hGuard => by
      have hCast : ((t + 1 : Nat) : Int) = (t : Int) + 1 := by omega
      have hGuardPrev : 0 < (gPow L).1 - 2 * (t : Int) * (gPow L).2 := by rw [hCast] at hGuard; grind
      obtain ⟨hCM, hCosM⟩ := quad1_drift_upper hAL hCL hCN hCos0 t hGuardPrev
      let M := N + t * L
      have hDM : 0 < pow25 M := pow25_pos M
      have hDL : 0 < pow25 L := pow25_pos L
      have hAM : 0 < (gPow M).1 := by
        have h1 : 0 < ((gPow L).1 - 2 * (t : Int) * (gPow L).2) * pow25 M :=
          Int.mul_pos hGuardPrev hDM
        have h2 : 0 < (gPow M).1 * pow25 L := by dsimp [M] at h1 ⊢; omega
        by_cases ha : 0 < (gPow M).1
        · exact ha
        · have hle : (gPow M).1 * pow25 L ≤ 0 :=
            Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (Int.le_of_lt hDL)
          omega
      have hEqIdx : N + (t + 1) * L = M + L := by dsimp [M]; grind
      rw [hEqIdx]
      have hGML := gPow_add M L
      have hDML : pow25 (M + L) = pow25 M * pow25 L := pow25_add M L
      have hCML : 0 < (gPow (M + L)).2 := by
        rw [hGML]; dsimp only
        exact Int.add_pos (Int.mul_pos hAM hCL) (Int.mul_pos hCM hAL)
      have hGapL : pow25 L - (gPow L).1 < (gPow L).2 := by
        have h := d_sub_a_lt_abs_c hAL (by omega)
        have ha : intAbs (gPow L).2 = (gPow L).2 := by unfold intAbs; split <;> omega
        rw [ha] at h; exact h
      obtain ⟨hAMle, hCMle⟩ := gPow_comp_le M
      have hAMhi : (gPow M).1 ≤ pow25 M := by unfold intAbs at hAMle; split at hAMle <;> omega
      have hCMhi : (gPow M).2 ≤ pow25 M := by unfold intAbs at hCMle; split at hCMle <;> omega
      obtain ⟨hALle, _⟩ := gPow_comp_le L
      have hALhi : (gPow L).1 ≤ pow25 L := by unfold intAbs at hALle; split at hALle <;> omega
      have hDrop1 : (gPow M).1 * (pow25 L - (gPow L).1) < pow25 M * (gPow L).2 := by
        have h1 : (gPow M).1 * (pow25 L - (gPow L).1) < (gPow M).1 * (gPow L).2 :=
          Int.mul_lt_mul_of_pos_left hGapL hAM
        have h2 : (gPow M).1 * (gPow L).2 ≤ pow25 M * (gPow L).2 :=
          Int.mul_le_mul_of_nonneg_right hAMhi (Int.le_of_lt hCL)
        omega
      have hDrop2 : (gPow M).2 * (gPow L).2 ≤ pow25 M * (gPow L).2 :=
        Int.mul_le_mul_of_nonneg_right hCMhi (Int.le_of_lt hCL)
      have hAMLlo : (gPow M).1 * pow25 L - 2 * (gPow L).2 * pow25 M < (gPow (M + L)).1 := by
        rw [hGML]; dsimp only; grind
      refine ⟨hCML, ?_⟩
      rw [hDML]
      have hMulDL := Int.mul_lt_mul_of_pos_right hAMLlo hDL
      have hMulIH := Int.mul_lt_mul_of_pos_right hCosM hDL
      dsimp [M] at hMulDL ⊢
      grind

theorem stay_quad4_chain_upper {U L a : Nat}
    (hL1 : 1 ≤ L) (hAU : 0 < (gPow U).1) (hCU : (gPow U).2 < 0)
    (hAL : 0 < (gPow L).1) (hCL : 0 < (gPow L).2)
    (hGuard : 0 < (gPow L).1 - 2 * (a : Int) * (gPow L).2)
    (hEnd : (gPow (U + a * L)).2 < 0) :
    ∀ c : Nat, c ≤ a → 0 < (gPow (U + c * L)).1 ∧ (gPow (U + c * L)).2 < 0
  | 0, _ => by
      have hz : U + 0 * L = U := by omega
      rw [hz]; exact ⟨hAU, hCU⟩
  | c + 1, hca => by
      obtain ⟨hAM, hCM⟩ := stay_quad4_chain_upper hL1 hAU hCU hAL hCL hGuard hEnd c (by omega)
      let M := U + c * L
      have hEq : U + (c + 1) * L = M + L := by dsimp [M]; grind
      rw [hEq]
      have hGML := gPow_add M L
      have hAML : 0 < (gPow (M + L)).1 := by
        rw [hGML]; dsimp only
        have hp1 := Int.mul_pos hAM hAL
        have hp2 : 0 < (-(gPow M).2) * (gPow L).2 := Int.mul_pos (by dsimp [M]; omega) hCL
        grind
      refine ⟨hAML, ?_⟩
      by_cases hNeg : (gPow (M + L)).2 < 0
      · exact hNeg
      · have hML1 : 1 ≤ M + L := by omega
        have hNe : (gPow (M + L)).2 ≠ 0 := gPow_im_ne_zero hML1
        have hPos : 0 < (gPow (M + L)).2 := by omega
        obtain ⟨hAMle, _⟩ := gPow_comp_le M
        have hAMhi : (gPow M).1 ≤ pow25 M := by unfold intAbs at hAMle; split at hAMle <;> omega
        have hCMLlt : (gPow (M + L)).2 < pow25 M * (gPow L).2 := by
          rw [hGML]; dsimp only
          have h1 : (gPow M).1 * (gPow L).2 ≤ pow25 M * (gPow L).2 :=
            Int.mul_le_mul_of_nonneg_right hAMhi (Int.le_of_lt hCL)
          have h2 : (gPow M).2 * (gPow L).1 < 0 := Int.mul_neg_of_neg_of_pos hCM hAL
          omega
        have hDL : 0 < pow25 L := pow25_pos L
        have hDML : pow25 (M + L) = pow25 M * pow25 L := pow25_add M L
        have hSinLt : intAbs (gPow (M + L)).2 * pow25 L < intAbs (gPow L).2 * pow25 (M + L) := by
          have ha1 : intAbs (gPow (M + L)).2 = (gPow (M + L)).2 := by unfold intAbs; split <;> omega
          have ha2 : intAbs (gPow L).2 = (gPow L).2 := by unfold intAbs; split <;> omega
          rw [ha1, ha2, hDML]
          have hm := Int.mul_lt_mul_of_pos_right hCMLlt hDL
          grind
        have hCos0 : (gPow L).1 * pow25 (M + L) < (gPow (M + L)).1 * pow25 L :=
          (cos_lt_iff_sin_gt (Int.le_of_lt hAML) (Int.le_of_lt hAL)).mp hSinLt
        let rem := a - (c + 1)
        have hGuardRem : 0 < (gPow L).1 - 2 * (rem : Int) * (gPow L).2 := by
          have hle : (rem : Int) ≤ (a : Int) := by dsimp [rem]; omega
          have hm : 2 * (rem : Int) * (gPow L).2 ≤ 2 * (a : Int) * (gPow L).2 :=
            Int.mul_le_mul_of_nonneg_right (by omega) (Int.le_of_lt hCL)
          omega
        obtain ⟨hEndPos, _⟩ := quad1_drift_upper hAL hCL hPos hCos0 rem hGuardRem
        have hEndEq : (M + L) + rem * L = U + a * L := by
          have hrc : (c + 1) + rem = a := by dsimp [rem]; omega
          dsimp [M]; grind
        rw [hEndEq] at hEndPos
        omega

theorem cmp_upper_of_next_neg {M L : Nat}
    (hAM : 0 < (gPow M).1) (hCM : (gPow M).2 < 0)
    (hAL : 0 < (gPow L).1) (hCL : 0 < (gPow L).2)
    (hNext : (gPow (M + L)).2 < 0) :
    (gPow L).2 * pow25 M < (-(gPow M).2) * pow25 L := by
  by_cases hLt : (gPow L).2 * pow25 M < (-(gPow M).2) * pow25 L
  · exact hLt
  · have hLe : (-(gPow M).2) * pow25 L ≤ (gPow L).2 * pow25 M := by omega
    have hDM : 0 < pow25 M := pow25_pos M
    have hDL : 0 < pow25 L := pow25_pos L
    have hCosLe : (gPow L).1 * pow25 M ≤ (gPow M).1 * pow25 L := by
      by_cases hEq : (-(gPow M).2) * pow25 L = (gPow L).2 * pow25 M
      · apply (nonneg_le_iff_sq_le
            (Int.mul_nonneg (Int.le_of_lt hAL) (Int.le_of_lt hDM))
            (Int.mul_nonneg (Int.le_of_lt hAM) (Int.le_of_lt hDL))).mpr
        have hNm := gPow_norm_sq M
        have hNl := gPow_norm_sq L
        have hSqEq : (gPow M).2 ^ 2 * (pow25 L) ^ 2 = (gPow L).2 ^ 2 * (pow25 M) ^ 2 := by
          have hc := congrArg (fun z : Int => z * z) hEq
          grind
        have hSumEq : ((gPow L).1 * pow25 M) ^ 2 + (gPow L).2 ^ 2 * (pow25 M) ^ 2 =
            ((gPow M).1 * pow25 L) ^ 2 + (gPow M).2 ^ 2 * (pow25 L) ^ 2 := by grind
        omega
      · have hSinStrict : intAbs (gPow M).2 * pow25 L < intAbs (gPow L).2 * pow25 M := by
          have ha1 : intAbs (gPow M).2 = -(gPow M).2 := by unfold intAbs; split <;> omega
          have ha2 : intAbs (gPow L).2 = (gPow L).2 := by unfold intAbs; split <;> omega
          rw [ha1, ha2]; omega
        exact Int.le_of_lt ((cos_lt_iff_sin_gt (Int.le_of_lt hAM) (Int.le_of_lt hAL)).mp hSinStrict)
    have hProd : ((-(gPow M).2) * (gPow L).1) * (pow25 L * pow25 M) ≤
        ((gPow M).1 * (gPow L).2) * (pow25 L * pow25 M) := by
      have hm := int_mul_le_mul_nonneg
        (Int.mul_nonneg (by omega) (Int.le_of_lt hDL))
        (Int.mul_nonneg (Int.le_of_lt hAL) (Int.le_of_lt hDM)) hLe hCosLe
      grind
    have hCancel := int_cancel_le_pos_right (Int.mul_pos hDL hDM) hProd
    have hGML := gPow_add M L
    rw [hGML] at hNext
    dsimp only at hNext
    grind

theorem sb_iter_upper {U L a : Nat} (hSB : SBValid U L)
    (hCos7 : 7 * pow25 U ≤ 10 * (gPow U).1)
    (hGuard : 0 < (gPow L).1 - 2 * (a : Int) * (gPow L).2)
    (hEnd : (gPow (U + a * L)).2 < 0) :
    ∀ c : Nat, c ≤ a →
      SBValid (U + c * L) L ∧ 7 * pow25 (U + c * L) ≤ 10 * (gPow (U + c * L)).1
  | 0, _ => by
      have hz : U + 0 * L = U := by omega
      rw [hz]; exact ⟨hSB, hCos7⟩
  | c + 1, hca => by
      obtain ⟨hSBc, hCos7c⟩ := sb_iter_upper hSB hCos7 hGuard hEnd c (by omega)
      have hQ4 := stay_quad4_chain_upper hSB.2.1 hSB.2.2.1 hSB.2.2.2.1 hSB.2.2.2.2.1 hSB.2.2.2.2.2.1 hGuard hEnd
      obtain ⟨hAM, hCM⟩ := hQ4 c (by omega)
      obtain ⟨_, hCNext⟩ := hQ4 (c + 1) hca
      let M := U + c * L
      have hEq : U + (c + 1) * L = M + L := by dsimp [M]; grind
      rw [hEq] at hCNext ⊢
      have hCmp := cmp_upper_of_next_neg hAM hCM hSBc.2.2.2.2.1 hSBc.2.2.2.2.2.1 hCNext
      have hSBnext := sb_step_upper hSBc hCmp
      refine ⟨hSBnext, ?_⟩
      -- Since (-C_{M+L}) * D_M < (-C_M) * D_{M+L}, A_M * D_{M+L} < A_{M+L} * D_M
      have hDM : 0 < pow25 M := pow25_pos M
      have hDML : pow25 (M + L) = pow25 M * pow25 L := pow25_add M L
      have hGML := gPow_add M L
      obtain ⟨hALle, _⟩ := gPow_comp_le L
      have hALhi : (gPow L).1 ≤ pow25 L := by unfold intAbs at hALle; split at hALle <;> omega
      have hShrink : (-(gPow (M + L)).2) * pow25 M < (-(gPow M).2) * pow25 (M + L) := by
        rw [hGML, hDML]; dsimp only
        have hCMneg : (gPow M).2 < 0 := hCM
        have h1 : (-(gPow M).2) * (gPow L).1 ≤ (-(gPow M).2) * pow25 L :=
          Int.mul_le_mul_of_nonneg_left hALhi (by omega)
        have h2 : 0 < (gPow M).1 * (gPow L).2 := Int.mul_pos hAM hSBc.2.2.2.2.2.1
        have h3 : (-(gPow M).2) * (gPow L).1 - (gPow M).1 * (gPow L).2 < (-(gPow M).2) * pow25 L := by omega
        have h4 := Int.mul_lt_mul_of_pos_right h3 hDM
        grind
      have hCosInc : (gPow M).1 * pow25 (M + L) < (gPow (M + L)).1 * pow25 M := by
        apply (cos_lt_iff_sin_gt (Int.le_of_lt hSBnext.2.2.1) (Int.le_of_lt hAM)).mp
        have hCMneg : (gPow M).2 < 0 := hCM
        have hCMLneg : (gPow (M + L)).2 < 0 := hSBnext.2.2.2.1
        have ha1 : intAbs (gPow (M + L)).2 = -(gPow (M + L)).2 := by unfold intAbs; split <;> omega
        have ha2 : intAbs (gPow M).2 = -(gPow M).2 := by unfold intAbs; split <;> omega
        rw [ha1, ha2]; exact hShrink
      have hP1 : (7 * pow25 (M + L)) * pow25 M ≤ (10 * (gPow M).1) * pow25 (M + L) := by
        have hm := Int.mul_le_mul_of_nonneg_right hCos7c (Int.le_of_lt (pow25_pos (M + L)))
        dsimp [M] at hm ⊢; grind
      have hP2 : (10 * (gPow M).1) * pow25 (M + L) < (10 * (gPow (M + L)).1) * pow25 M := by grind
      exact int_cancel_le_pos_right hDM (by omega)

theorem telescope_upper_sin {U L a : Nat} (hSB : SBValid U L)
    (hCos7 : 7 * pow25 U ≤ 10 * (gPow U).1)
    (hGuard : 0 < (gPow L).1 - 2 * (a : Int) * (gPow L).2)
    (hEnd : (gPow (U + a * L)).2 < 0) :
    ∀ d : Nat, d ≤ a →
      (d : Int) * 7 * (gPow L).2 * pow25 (U + (a - d) * L) ≤
        10 * pow25 L * (-(gPow (U + (a - d) * L)).2)
  | 0, _ => by
      have hz : a - 0 = a := by omega
      rw [hz]
      have hDL : 0 ≤ 10 * pow25 L := by have := pow25_pos L; omega
      have hEndPos : 0 ≤ -(gPow (U + a * L)).2 := by omega
      have hR : 0 ≤ (10 * pow25 L) * (-(gPow (U + a * L)).2) := Int.mul_nonneg hDL hEndPos
      simpa using hR
  | d + 1, hda => by
      have ih := telescope_upper_sin hSB hCos7 hGuard hEnd d (by omega)
      let c := a - (d + 1)
      have hc1 : a - d = c + 1 := by dsimp [c]; omega
      rw [hc1] at ih
      have hca : c ≤ a := by dsimp [c]; omega
      obtain ⟨hSBc, hCos7c⟩ := sb_iter_upper hSB hCos7 hGuard hEnd c hca
      let M := U + c * L
      have hEq : U + (c + 1) * L = M + L := by dsimp [M]; grind
      rw [hEq] at ih
      have hCM : (gPow M).2 < 0 := hSBc.2.2.2.1
      have hCL : 0 < (gPow L).2 := hSBc.2.2.2.2.2.1
      have hDL : 0 < pow25 L := pow25_pos L
      obtain ⟨hALle, _⟩ := gPow_comp_le L
      have hALhi : (gPow L).1 ≤ pow25 L := by unfold intAbs at hALle; split at hALle <;> omega
      have hGML := gPow_add M L
      have hDML : pow25 (M + L) = pow25 M * pow25 L := pow25_add M L
      have hStepDiff : 7 * (gPow L).2 * pow25 M ≤
          10 * pow25 L * (-(gPow M).2) - 10 * (-(gPow (M + L)).2) := by
        rw [hGML]; dsimp only
        have h1 : 0 ≤ 10 * (-(gPow M).2) * (pow25 L - (gPow L).1) :=
          Int.mul_nonneg (by omega) (by omega)
        have h2 : (7 * pow25 M) * (gPow L).2 ≤ (10 * (gPow M).1) * (gPow L).2 :=
          Int.mul_le_mul_of_nonneg_right hCos7c (Int.le_of_lt hCL)
        grind
      have hStepScaled := Int.mul_le_mul_of_nonneg_right hStepDiff (Int.le_of_lt hDL)
      have hComb : (((d + 1 : Nat) : Int) * 7 * (gPow L).2 * pow25 M) * pow25 L ≤
          (10 * pow25 L * (-(gPow M).2)) * pow25 L := by
        rw [hDML] at ih
        grind
      exact int_cancel_le_pos_right hDL hComb

theorem sb_jump_upper_and_pos {U L a : Nat} (ha1 : 1 ≤ a)
    (hSB : SBValid U L) (hPos : PosBelow (U + L))
    (hCos7 : 7 * pow25 U ≤ 10 * (gPow U).1)
    (hGuard : 0 < (gPow L).1 - 2 * (a : Int) * (gPow L).2)
    (hEnd : (gPow (U + a * L)).2 < 0)
    (hEndMargin : 2 * pow25 (U + a * L) < 25 * ((U + a * L : Nat) : Int) * (-(gPow (U + a * L)).2))
    (hSemiMargin : 2 ≤ a → 20 * pow25 L < 175 * ((a - 1 : Nat) : Int) * (L : Int) * (gPow L).2) :
    SBValid (U + a * L) L ∧ PosBelow ((U + a * L) + L) := by
  have hIter := sb_iter_upper hSB hCos7 hGuard hEnd
  have hTele := telescope_upper_sin hSB hCos7 hGuard hEnd
  have hSliceMargin : ∀ c : Nat, 1 ≤ c → c ≤ a →
      2 * pow25 (U + c * L) < 25 * ((U + c * L : Nat) : Int) * (-(gPow (U + c * L)).2) := by
    intro c hc1 hca
    by_cases hEq : c = a
    · subst hEq; exact hEndMargin
    · have ha2 : 2 ≤ a := by omega
      have hSemi := hSemiMargin ha2
      let d := a - c
      have hd_le : d ≤ a := by omega
      have hcd : a - d = c := by dsimp [d]; omega
      have hTd := hTele d hd_le
      rw [hcd] at hTd
      have hProdGe : ((a - 1 : Nat) : Int) ≤ (c : Int) * (d : Int) := by
        have hF1 : 0 ≤ ((c : Int) - 1) * ((d : Int) - 1) :=
          Int.mul_nonneg (by omega) (by dsimp [d]; omega)
        have hSum : (c : Int) + (d : Int) = (a : Int) := by dsimp [d]; omega
        have ha1' : ((a - 1 : Nat) : Int) = (a : Int) - 1 := by omega
        grind
      have hDL : 0 < pow25 L := pow25_pos L
      have hCL : 0 < (gPow L).2 := hSB.2.2.2.2.2.1
      have hDM : 0 < pow25 (U + c * L) := pow25_pos (U + c * L)
      have hUpos : (c : Int) * (L : Int) < ((U + c * L : Nat) : Int) := by
        have hU1 := hSB.1; omega
      have hStep1 : (20 * pow25 L) * pow25 (U + c * L) <
          (175 * ((a - 1 : Nat) : Int) * (L : Int) * (gPow L).2) * pow25 (U + c * L) :=
        Int.mul_lt_mul_of_pos_right hSemi hDM
      have hStep2 : (175 * ((a - 1 : Nat) : Int) * (L : Int) * (gPow L).2) * pow25 (U + c * L) ≤
          (175 * ((c : Int) * (d : Int)) * (L : Int) * (gPow L).2) * pow25 (U + c * L) := by
        have hPosFactor : 0 ≤ 175 * (L : Int) * (gPow L).2 * pow25 (U + c * L) :=
          Int.mul_nonneg (Int.mul_nonneg (by have := hSB.2.1; omega) (Int.le_of_lt hCL)) (Int.le_of_lt hDM)
        have hm := Int.mul_le_mul_of_nonneg_right hProdGe hPosFactor
        grind
      have hStep3 : 25 * ((c : Int) * (L : Int)) * ((d : Int) * 7 * (gPow L).2 * pow25 (U + c * L)) ≤
          25 * ((U + c * L : Nat) : Int) * (10 * pow25 L * (-(gPow (U + c * L)).2)) := by
        have hPosLhs : 0 ≤ (d : Int) * 7 * (gPow L).2 * pow25 (U + c * L) :=
          Int.mul_nonneg (Int.mul_nonneg (by dsimp [d]; omega) (Int.le_of_lt hCL)) (Int.le_of_lt hDM)
        exact int_mul_le_mul_nonneg (by have := hSB.2.1; omega) hPosLhs (by omega) hTd
      have hComb : (2 * pow25 (U + c * L)) * (10 * pow25 L) <
          (25 * ((U + c * L : Nat) : Int) * (-(gPow (U + c * L)).2)) * (10 * pow25 L) := by grind
      exact int_cancel_pos_right (by omega) hComb
  have hPosIter : ∀ c : Nat, c ≤ a → PosBelow ((U + c * L) + L) := by
    intro c
    induction c with
    | zero =>
        intro _
        have hz : (U + 0 * L) + L = U + L := by omega
        rw [hz]; exact hPos
    | succ c ih =>
        intro hca
        have hPrev := ih (by omega)
        obtain ⟨hSBnext, _⟩ := hIter (c + 1) hca
        have hMarg := hSliceMargin (c + 1) (by omega) hca
        intro n hn1 hnLt
        by_cases hOld : n < (U + c * L) + L
        · exact hPrev n hn1 hOld
        · have hGe : U + (c + 1) * L ≤ n := by grind
          by_cases hQ4 : 0 < (gPow n).1 ∧ (gPow n).2 < 0
          · obtain ⟨hAn, hCn⟩ := hQ4
            have hSBsin := (hSBnext.2.2.2.2.2.2.1 n hn1 hnLt (Int.le_of_lt hAn)).1 hCn
            let Mc := U + (c + 1) * L
            have hDMc : 0 < pow25 Mc := pow25_pos Mc
            have hDn : 0 < pow25 n := pow25_pos n
            have hCMcPos : 0 < -(gPow Mc).2 := by have := hSBnext.2.2.2.1; dsimp [Mc]; omega
            have hP1 : (2 * pow25 n) * pow25 Mc <
                (25 * (Mc : Int) * (-(gPow Mc).2)) * pow25 n := by
              have hm := Int.mul_lt_mul_of_pos_right hMarg hDn
              dsimp [Mc] at hm ⊢; grind
            have hP2 : (25 * (Mc : Int)) * ((-(gPow Mc).2) * pow25 n) ≤
                (25 * (n : Int)) * ((-(gPow n).2) * pow25 Mc) :=
              int_mul_le_mul_nonneg (by omega) (Int.mul_nonneg (Int.le_of_lt hCMcPos) (Int.le_of_lt hDn))
                (by have hMcLe : Mc ≤ n := hGe; omega) hSBsin
            have hComb : (2 * pow25 n) * pow25 Mc <
                (25 * (n : Int) * (-(gPow n).2)) * pow25 Mc := by grind
            exact unitKick_pos_of_sin_gt_two hAn hCn (int_cancel_pos_right hDMc hComb)
          · apply unitKick_pos_of_not_fourth_quad hn1
            by_cases ha : (gPow n).1 ≤ 0
            · exact Or.inl ha
            · exact Or.inr (by omega)
  have _ := ha1
  exact ⟨(hIter a (Nat.le_refl a)).1, hPosIter a (Nat.le_refl a)⟩

theorem quad4_drift_lower {U N : Nat} (hAU : 0 < (gPow U).1) (hCU : (gPow U).2 < 0)
    (hCN : (gPow N).2 < 0) (hCos0 : (gPow U).1 * pow25 N < (gPow N).1 * pow25 U) :
    ∀ t : Nat, 0 < (gPow U).1 - 2 * (t : Int) * (-(gPow U).2) →
      (gPow (N + t * U)).2 < 0 ∧
      ((gPow U).1 - 2 * (t : Int) * (-(gPow U).2)) * pow25 (N + t * U) <
        (gPow (N + t * U)).1 * pow25 U
  | 0, _ => by
      have hz : N + 0 * U = N := by omega
      rw [hz]; refine ⟨hCN, ?_⟩; simpa using hCos0
  | t + 1, hGuard => by
      have hCast : ((t + 1 : Nat) : Int) = (t : Int) + 1 := by omega
      have hGuardPrev : 0 < (gPow U).1 - 2 * (t : Int) * (-(gPow U).2) := by rw [hCast] at hGuard; grind
      obtain ⟨hCM, hCosM⟩ := quad4_drift_lower hAU hCU hCN hCos0 t hGuardPrev
      let M := N + t * U
      have hDM : 0 < pow25 M := pow25_pos M
      have hDU : 0 < pow25 U := pow25_pos U
      have hAM : 0 < (gPow M).1 := by
        have h1 : 0 < ((gPow U).1 - 2 * (t : Int) * (-(gPow U).2)) * pow25 M :=
          Int.mul_pos hGuardPrev hDM
        have h2 : 0 < (gPow M).1 * pow25 U := by dsimp [M] at h1 ⊢; omega
        by_cases ha : 0 < (gPow M).1
        · exact ha
        · have hle : (gPow M).1 * pow25 U ≤ 0 :=
            Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (Int.le_of_lt hDU)
          omega
      have hEqIdx : N + (t + 1) * U = M + U := by dsimp [M]; grind
      rw [hEqIdx]
      have hGMU := gPow_add M U
      have hDMU : pow25 (M + U) = pow25 M * pow25 U := pow25_add M U
      have hCMU : (gPow (M + U)).2 < 0 := by
        rw [hGMU]; dsimp only
        have hp1 : (gPow M).1 * (gPow U).2 < 0 := Int.mul_neg_of_pos_of_neg hAM hCU
        have hp2 : (gPow M).2 * (gPow U).1 < 0 := Int.mul_neg_of_neg_of_pos hCM hAU
        omega
      have hGapU : pow25 U - (gPow U).1 < -(gPow U).2 := by
        have h := d_sub_a_lt_abs_c hAU (by omega)
        have ha : intAbs (gPow U).2 = -(gPow U).2 := by unfold intAbs; split <;> omega
        rw [ha] at h; exact h
      obtain ⟨hAMle, hCMle⟩ := gPow_comp_le M
      have hAMhi : (gPow M).1 ≤ pow25 M := by unfold intAbs at hAMle; split at hAMle <;> omega
      have hCMhi : -(gPow M).2 ≤ pow25 M := by unfold intAbs at hCMle; split at hCMle <;> omega
      have hDrop1 : (gPow M).1 * (pow25 U - (gPow U).1) < pow25 M * (-(gPow U).2) := by
        have h1 : (gPow M).1 * (pow25 U - (gPow U).1) < (gPow M).1 * (-(gPow U).2) :=
          Int.mul_lt_mul_of_pos_left hGapU hAM
        have h2 : (gPow M).1 * (-(gPow U).2) ≤ pow25 M * (-(gPow U).2) :=
          Int.mul_le_mul_of_nonneg_right hAMhi (by omega)
        omega
      have hDrop2 : (-(gPow M).2) * (-(gPow U).2) ≤ pow25 M * (-(gPow U).2) :=
        Int.mul_le_mul_of_nonneg_right hCMhi (by omega)
      have hAMUlo : (gPow M).1 * pow25 U - 2 * (-(gPow U).2) * pow25 M < (gPow (M + U)).1 := by
        rw [hGMU]; dsimp only; grind
      refine ⟨hCMU, ?_⟩
      rw [hDMU]
      have hMulDU := Int.mul_lt_mul_of_pos_right hAMUlo hDU
      have hMulIH := Int.mul_lt_mul_of_pos_right hCosM hDU
      dsimp [M] at hMulDU ⊢
      grind

theorem stay_quad1_chain_lower {U L a : Nat}
    (hU1 : 1 ≤ U) (hAU : 0 < (gPow U).1) (hCU : (gPow U).2 < 0)
    (hAL : 0 < (gPow L).1) (hCL : 0 < (gPow L).2)
    (hGuard : 0 < (gPow U).1 - 2 * (a : Int) * (-(gPow U).2))
    (hEnd : 0 < (gPow (L + a * U)).2) :
    ∀ c : Nat, c ≤ a → 0 < (gPow (L + c * U)).1 ∧ 0 < (gPow (L + c * U)).2
  | 0, _ => by
      have hz : L + 0 * U = L := by omega
      rw [hz]; exact ⟨hAL, hCL⟩
  | c + 1, hca => by
      obtain ⟨hAM, hCM⟩ := stay_quad1_chain_lower hU1 hAU hCU hAL hCL hGuard hEnd c (by omega)
      let M := L + c * U
      have hEq : L + (c + 1) * U = M + U := by dsimp [M]; grind
      rw [hEq]
      have hGMU := gPow_add M U
      have hAMU : 0 < (gPow (M + U)).1 := by
        rw [hGMU]; dsimp only
        have hp1 := Int.mul_pos hAM hAU
        have hp2 : 0 < (gPow M).2 * (-(gPow U).2) := Int.mul_pos hCM (by omega)
        grind
      refine ⟨hAMU, ?_⟩
      by_cases hPos : 0 < (gPow (M + U)).2
      · exact hPos
      · have hMU1 : 1 ≤ M + U := by omega
        have hNe : (gPow (M + U)).2 ≠ 0 := gPow_im_ne_zero hMU1
        have hNeg : (gPow (M + U)).2 < 0 := by omega
        obtain ⟨hAMle, _⟩ := gPow_comp_le M
        have hAMhi : (gPow M).1 ≤ pow25 M := by unfold intAbs at hAMle; split at hAMle <;> omega
        have hCMUlt : -(gPow (M + U)).2 < pow25 M * (-(gPow U).2) := by
          rw [hGMU]; dsimp only
          have h1 : (gPow M).1 * (-(gPow U).2) ≤ pow25 M * (-(gPow U).2) :=
            Int.mul_le_mul_of_nonneg_right hAMhi (by omega)
          have h2 : 0 < (gPow M).2 * (gPow U).1 := Int.mul_pos hCM hAU
          grind
        have hDU : 0 < pow25 U := pow25_pos U
        have hDMU : pow25 (M + U) = pow25 M * pow25 U := pow25_add M U
        have hSinLt : intAbs (gPow (M + U)).2 * pow25 U < intAbs (gPow U).2 * pow25 (M + U) := by
          have ha1 : intAbs (gPow (M + U)).2 = -(gPow (M + U)).2 := by unfold intAbs; split <;> omega
          have ha2 : intAbs (gPow U).2 = -(gPow U).2 := by unfold intAbs; split <;> omega
          rw [ha1, ha2, hDMU]
          have hm := Int.mul_lt_mul_of_pos_right hCMUlt hDU
          grind
        have hCos0 : (gPow U).1 * pow25 (M + U) < (gPow (M + U)).1 * pow25 U :=
          (cos_lt_iff_sin_gt (Int.le_of_lt hAMU) (Int.le_of_lt hAU)).mp hSinLt
        let rem := a - (c + 1)
        have hGuardRem : 0 < (gPow U).1 - 2 * (rem : Int) * (-(gPow U).2) := by
          have hle : (rem : Int) ≤ (a : Int) := by dsimp [rem]; omega
          have hm : 2 * (rem : Int) * (-(gPow U).2) ≤ 2 * (a : Int) * (-(gPow U).2) :=
            Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
          omega
        obtain ⟨hEndNeg, _⟩ := quad4_drift_lower hAU hCU hNeg hCos0 rem hGuardRem
        have hEndEq : (M + U) + rem * U = L + a * U := by
          have hrc : (c + 1) + rem = a := by dsimp [rem]; omega
          dsimp [M]; grind
        rw [hEndEq] at hEndNeg
        omega

theorem cmp_lower_of_next_pos {U M : Nat}
    (hAU : 0 < (gPow U).1) (hCU : (gPow U).2 < 0)
    (hAM : 0 < (gPow M).1) (hCM : 0 < (gPow M).2)
    (hNext : 0 < (gPow (M + U)).2) :
    (-(gPow U).2) * pow25 M < (gPow M).2 * pow25 U := by
  by_cases hLt : (-(gPow U).2) * pow25 M < (gPow M).2 * pow25 U
  · exact hLt
  · have hLe : (gPow M).2 * pow25 U ≤ (-(gPow U).2) * pow25 M := by omega
    have hDU : 0 < pow25 U := pow25_pos U
    have hDM : 0 < pow25 M := pow25_pos M
    have hCosLe : (gPow U).1 * pow25 M ≤ (gPow M).1 * pow25 U := by
      by_cases hEq : (gPow M).2 * pow25 U = (-(gPow U).2) * pow25 M
      · apply (nonneg_le_iff_sq_le
            (Int.mul_nonneg (Int.le_of_lt hAU) (Int.le_of_lt hDM))
            (Int.mul_nonneg (Int.le_of_lt hAM) (Int.le_of_lt hDU))).mpr
        have hNu := gPow_norm_sq U
        have hNm := gPow_norm_sq M
        have hSqEq : (gPow M).2 ^ 2 * (pow25 U) ^ 2 = (gPow U).2 ^ 2 * (pow25 M) ^ 2 := by
          have hc := congrArg (fun z : Int => z * z) hEq
          grind
        have hSumEq : ((gPow U).1 * pow25 M) ^ 2 + (gPow U).2 ^ 2 * (pow25 M) ^ 2 =
            ((gPow M).1 * pow25 U) ^ 2 + (gPow M).2 ^ 2 * (pow25 U) ^ 2 := by grind
        omega
      · have hSinStrict : intAbs (gPow M).2 * pow25 U < intAbs (gPow U).2 * pow25 M := by
          have ha1 : intAbs (gPow M).2 = (gPow M).2 := by unfold intAbs; split <;> omega
          have ha2 : intAbs (gPow U).2 = -(gPow U).2 := by unfold intAbs; split <;> omega
          rw [ha1, ha2]; omega
        exact Int.le_of_lt ((cos_lt_iff_sin_gt (Int.le_of_lt hAM) (Int.le_of_lt hAU)).mp hSinStrict)
    have hProd : ((gPow M).2 * (gPow U).1) * (pow25 U * pow25 M) ≤
        ((gPow M).1 * (-(gPow U).2)) * (pow25 U * pow25 M) := by
      have hm := int_mul_le_mul_nonneg
        (Int.mul_nonneg (Int.le_of_lt hCM) (Int.le_of_lt hDU))
        (Int.mul_nonneg (Int.le_of_lt hAU) (Int.le_of_lt hDM)) hLe hCosLe
      grind
    have hCancel := int_cancel_le_pos_right (Int.mul_pos hDU hDM) hProd
    have hGMU := gPow_add M U
    rw [hGMU] at hNext
    dsimp only at hNext
    grind

theorem sb_jump_lower_and_pos {U L a : Nat} (ha1 : 1 ≤ a)
    (hSB : SBValid U L) (hPos : PosBelow (U + L))
    (hGuard : 0 < (gPow U).1 - 2 * (a : Int) * (-(gPow U).2))
    (hEnd : 0 < (gPow (L + a * U)).2)
    (hUMargin : 2 * pow25 U < 25 * (U : Int) * (-(gPow U).2)) :
    SBValid U (L + a * U) ∧ PosBelow (U + (L + a * U)) := by
  have _ := ha1
  have hQ1 := stay_quad1_chain_lower hSB.1 hSB.2.2.1 hSB.2.2.2.1 hSB.2.2.2.2.1 hSB.2.2.2.2.2.1 hGuard hEnd
  have hIter : ∀ c : Nat, c ≤ a → SBValid U (L + c * U) ∧ PosBelow (U + (L + c * U)) := by
    intro c
    induction c with
    | zero =>
        intro _
        have hz : L + 0 * U = L := by omega
        rw [hz]; exact ⟨hSB, hPos⟩
    | succ c ih =>
        intro hca
        obtain ⟨hSBc, hPosc⟩ := ih (by omega)
        obtain ⟨hAM, hCM⟩ := hQ1 c (by omega)
        obtain ⟨_, hCNext⟩ := hQ1 (c + 1) hca
        let M := L + c * U
        have hEq : L + (c + 1) * U = M + U := by dsimp [M]; grind
        rw [hEq] at hCNext ⊢
        have hCmp := cmp_lower_of_next_pos hSBc.2.2.1 hSBc.2.2.2.1 hAM hCM hCNext
        have hSBnext := sb_step_lower hSBc hCmp
        refine ⟨hSBnext, ?_⟩
        intro n hn1 hnLt
        by_cases hOld : n < U + M
        · exact hPosc n hn1 hOld
        · have hGe : U < n := by have := hSB.2.1; dsimp [M] at hOld; omega
          by_cases hQ4 : 0 < (gPow n).1 ∧ (gPow n).2 < 0
          · obtain ⟨hAn, hCn⟩ := hQ4
            have hSBsin := (hSBnext.2.2.2.2.2.2.1 n hn1 hnLt (Int.le_of_lt hAn)).1 hCn
            have hDU : 0 < pow25 U := pow25_pos U
            have hDn : 0 < pow25 n := pow25_pos n
            have hCUPos : 0 < -(gPow U).2 := by have := hSBnext.2.2.2.1; omega
            have hP1 : (2 * pow25 n) * pow25 U < (25 * (U : Int) * (-(gPow U).2)) * pow25 n := by
              have hm := Int.mul_lt_mul_of_pos_right hUMargin hDn
              grind
            have hP2 : (25 * (U : Int)) * ((-(gPow U).2) * pow25 n) ≤
                (25 * (n : Int)) * ((-(gPow n).2) * pow25 U) :=
              int_mul_le_mul_nonneg (by omega) (Int.mul_nonneg (Int.le_of_lt hCUPos) (Int.le_of_lt hDn))
                (by omega) hSBsin
            have hComb : (2 * pow25 n) * pow25 U < (25 * (n : Int) * (-(gPow n).2)) * pow25 U := by grind
            exact unitKick_pos_of_sin_gt_two hAn hCn (int_cancel_pos_right hDU hComb)
          · apply unitKick_pos_of_not_fourth_quad hn1
            by_cases ha : (gPow n).1 ≤ 0
            · exact Or.inl ha
            · exact Or.inr (by omega)
  exact hIter a (Nat.le_refl a)

/-- Executable Stern–Brocot ball-chain state `(U, L, bU, bL)`. -/
abbrev SBState := Nat × Nat × ComplexBall × ComplexBall

def SBStateValid (S : Int) (st : SBState) : Prop :=
  let U := st.1
  let L := st.2.1
  let bU := st.2.2.1
  let bL := st.2.2.2
  BallValid S U bU ∧ BallValid S L bL ∧ SBValid U L ∧ PosBelow (U + L)

/-- One partial-quotient transition (`isUpperJump = true` jumps `U ↦ U + a*L`,
`isUpperJump = false` jumps `L ↦ L + a*U`, where `a = powMulAcc 1 1 bs`). -/
def sbExecStep (S : Int) (st : SBState) (cmd : Bool × List Bool) : Option SBState :=
  let U := st.1
  let L := st.2.1
  let bU := st.2.2.1
  let bL := st.2.2.2
  let isUp := cmd.1
  let bs := cmd.2
  let a := powMulAcc 1 1 bs
  if isUp then
    let U' := U + powMulAcc L L bs
    let bPow := cballPowAcc S bL bL bs
    let bU' := cballMul S bU bPow
    let g1 := decide (7 * S ≤ 10 * (bU.1 - bU.2.2))
    let g2 := decide (0 < (bL.1 - bL.2.2) - 2 * (a : Int) * (bL.2.1 + bL.2.2))
    let g3 := decide (bU'.2.1 + bU'.2.2 < 0)
    let g4 := decide (2 * S < 25 * (U' : Int) * (-bU'.2.1 - bU'.2.2))
    let g5 := decide (a < 2 ∨ 20 * S < 175 * ((a - 1 : Nat) : Int) * (L : Int) * (bL.2.1 - bL.2.2))
    if g1 && g2 && g3 && g4 && g5 then some (U', L, bU', bL) else none
  else
    let L' := L + powMulAcc U U bs
    let bPow := cballPowAcc S bU bU bs
    let bL' := cballMul S bL bPow
    let g1 := decide (0 < (bU.1 - bU.2.2) - 2 * (a : Int) * (-bU.2.1 + bU.2.2))
    let g2 := decide (0 < bL'.2.1 - bL'.2.2)
    let g3 := decide (2 * S < 25 * (U : Int) * (-bU.2.1 - bU.2.2))
    if g1 && g2 && g3 then some (U, L', bU, bL') else none

def sbExecChain (S : Int) : SBState → List (Bool × List Bool) → Option SBState
  | st, [] => some st
  | st, cmd :: rest =>
      match sbExecStep S st cmd with
      | none => none
      | some st' => sbExecChain S st' rest

theorem sbExecStep_sound (S : Int) (hS : 0 < S) {st st' : SBState} {cmd : Bool × List Bool}
    (hv : SBStateValid S st) (hStep : sbExecStep S st cmd = some st') :
    SBStateValid S st' := by
  rcases st with ⟨U, L, bU, bL⟩
  rcases cmd with ⟨isUp, bs⟩
  obtain ⟨hvU, hvL, hSB, hPos⟩ := hv
  unfold sbExecStep at hStep
  dsimp only at hStep hvU hvL hSB hPos
  let a := powMulAcc 1 1 bs
  have ha1 : 1 ≤ a := powMulAcc_pos bs 1 (Nat.le_refl 1)
  cases isUp
  · -- Odd -> Even (`isUp = false`)
    simp only [Bool.false_eq_true, ↓reduceIte] at hStep
    split at hStep
    · rename_i hCond
      injection hStep with hEq
      rw [← hEq]
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond
      obtain ⟨⟨hg1, hg2⟩, hg3⟩ := hCond
      have hPowVal : powMulAcc U U bs = a * U := by
        have h := powMulAcc_scale U bs 1
        rw [Nat.one_mul] at h; exact h
      let bPow := cballPowAcc S bU bU bs
      have hvPow : BallValid S (powMulAcc U U bs) bPow :=
        cballPowAcc_valid S hS U bU hvU bs U bU hvU
      let bL' := cballMul S bL bPow
      have hvL' : BallValid S (L + powMulAcc U U bs) bL' := cballMul_valid S hS hvL hvPow
      obtain ⟨hxUlo, _⟩ := ball_x_bounds hvU
      obtain ⟨hyUlo, _⟩ := ball_y_bounds hvU
      obtain ⟨hyL'lo, _⟩ := ball_y_bounds hvL'
      have hDU : 0 < pow25 U := pow25_pos U
      have hDL' : 0 < pow25 (L + powMulAcc U U bs) := pow25_pos _
      have hGuard : 0 < (gPow U).1 - 2 * (a : Int) * (-(gPow U).2) := by
        have h1 : ((bU.1 - bU.2.2) - 2 * (a : Int) * (-bU.2.1 + bU.2.2)) * pow25 U ≤
            S * ((gPow U).1 - 2 * (a : Int) * (-(gPow U).2)) := by
          have hm : 2 * (a : Int) * (S * (-(gPow U).2)) ≤ 2 * (a : Int) * ((-bU.2.1 + bU.2.2) * pow25 U) :=
            Int.mul_le_mul_of_nonneg_left (by grind) (by omega)
          grind
        have h2 : 0 < ((bU.1 - bU.2.2) - 2 * (a : Int) * (-bU.2.1 + bU.2.2)) * pow25 U :=
          Int.mul_pos hg1 hDU
        have h3 : 0 < S * ((gPow U).1 - 2 * (a : Int) * (-(gPow U).2)) := by omega
        by_cases hg : 0 < (gPow U).1 - 2 * (a : Int) * (-(gPow U).2)
        · exact hg
        · have hle : S * ((gPow U).1 - 2 * (a : Int) * (-(gPow U).2)) ≤ 0 :=
            Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt hS) (by omega)
          omega
      have hEnd : 0 < (gPow (L + a * U)).2 := by
        rw [← hPowVal]
        have h1 : 0 < (bL'.2.1 - bL'.2.2) * pow25 (L + powMulAcc U U bs) := Int.mul_pos hg2 hDL'
        have h2 : 0 < S * (gPow (L + powMulAcc U U bs)).2 := by omega
        by_cases hc : 0 < (gPow (L + powMulAcc U U bs)).2
        · exact hc
        · have hle : S * (gPow (L + powMulAcc U U bs)).2 ≤ 0 :=
            Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt hS) (by omega)
          omega
      have hUMargin : 2 * pow25 U < 25 * (U : Int) * (-(gPow U).2) := by
        have h1 : (2 * S) * pow25 U < (25 * (U : Int) * (-bU.2.1 - bU.2.2)) * pow25 U :=
          Int.mul_lt_mul_of_pos_right hg3 hDU
        have h2 : (25 * (U : Int)) * ((-bU.2.1 - bU.2.2) * pow25 U) ≤
            (25 * (U : Int)) * (S * (-(gPow U).2)) :=
          Int.mul_le_mul_of_nonneg_left (by grind) (by omega)
        have hComb : (2 * pow25 U) * S < (25 * (U : Int) * (-(gPow U).2)) * S := by grind
        exact int_cancel_pos_right hS hComb
      obtain ⟨hSB', hPos'⟩ := sb_jump_lower_and_pos ha1 hSB hPos hGuard hEnd hUMargin
      rw [← hPowVal] at hSB' hPos'
      exact ⟨hvU, hvL', hSB', hPos'⟩
    · contradiction
  · -- Even -> Odd (`isUp = true`)
    simp only [↓reduceIte] at hStep
    split at hStep
    · rename_i hCond
      injection hStep with hEq
      rw [← hEq]
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond
      obtain ⟨⟨⟨⟨hg1, hg2⟩, hg3⟩, hg4⟩, hg5⟩ := hCond
      have hPowVal : powMulAcc L L bs = a * L := by
        have h := powMulAcc_scale L bs 1
        rw [Nat.one_mul] at h; exact h
      let bPow := cballPowAcc S bL bL bs
      have hvPow : BallValid S (powMulAcc L L bs) bPow :=
        cballPowAcc_valid S hS L bL hvL bs L bL hvL
      let bU' := cballMul S bU bPow
      have hvU' : BallValid S (U + powMulAcc L L bs) bU' := cballMul_valid S hS hvU hvPow
      obtain ⟨hxUlo, _⟩ := ball_x_bounds hvU
      obtain ⟨hxLlo, _⟩ := ball_x_bounds hvL
      obtain ⟨hyLlo, hyLhi⟩ := ball_y_bounds hvL
      obtain ⟨hyU'lo, hyU'hi⟩ := ball_y_bounds hvU'
      have hDU : 0 < pow25 U := pow25_pos U
      have hDL : 0 < pow25 L := pow25_pos L
      have hDU' : 0 < pow25 (U + powMulAcc L L bs) := pow25_pos _
      have hCos7 : 7 * pow25 U ≤ 10 * (gPow U).1 := by
        have h1 : (7 * S) * pow25 U ≤ (10 * (bU.1 - bU.2.2)) * pow25 U :=
          Int.mul_le_mul_of_nonneg_right hg1 (Int.le_of_lt hDU)
        have h2 : 10 * ((bU.1 - bU.2.2) * pow25 U) ≤ 10 * (S * (gPow U).1) :=
          Int.mul_le_mul_of_nonneg_left hxUlo (by omega)
        have hComb : (7 * pow25 U) * S ≤ (10 * (gPow U).1) * S := by grind
        exact int_cancel_le_pos_right hS hComb
      have hGuard : 0 < (gPow L).1 - 2 * (a : Int) * (gPow L).2 := by
        have h1 : ((bL.1 - bL.2.2) - 2 * (a : Int) * (bL.2.1 + bL.2.2)) * pow25 L ≤
            S * ((gPow L).1 - 2 * (a : Int) * (gPow L).2) := by
          have hm : 2 * (a : Int) * (S * (gPow L).2) ≤ 2 * (a : Int) * ((bL.2.1 + bL.2.2) * pow25 L) :=
            Int.mul_le_mul_of_nonneg_left hyLhi (by omega)
          grind
        have h2 : 0 < ((bL.1 - bL.2.2) - 2 * (a : Int) * (bL.2.1 + bL.2.2)) * pow25 L :=
          Int.mul_pos hg2 hDL
        have h3 : 0 < S * ((gPow L).1 - 2 * (a : Int) * (gPow L).2) := by omega
        by_cases hg : 0 < (gPow L).1 - 2 * (a : Int) * (gPow L).2
        · exact hg
        · have hle : S * ((gPow L).1 - 2 * (a : Int) * (gPow L).2) ≤ 0 :=
            Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt hS) (by omega)
          omega
      have hEnd : (gPow (U + a * L)).2 < 0 := by
        rw [← hPowVal]
        have h1 : (bU'.2.1 + bU'.2.2) * pow25 (U + powMulAcc L L bs) < 0 * pow25 (U + powMulAcc L L bs) :=
          Int.mul_lt_mul_of_pos_right hg3 hDU'
        have h2 : S * (gPow (U + powMulAcc L L bs)).2 < 0 := by omega
        by_cases hc : (gPow (U + powMulAcc L L bs)).2 < 0
        · exact hc
        · have hge : 0 ≤ S * (gPow (U + powMulAcc L L bs)).2 :=
            Int.mul_nonneg (Int.le_of_lt hS) (by omega)
          omega
      have hEndMargin : 2 * pow25 (U + a * L) < 25 * ((U + a * L : Nat) : Int) * (-(gPow (U + a * L)).2) := by
        rw [← hPowVal]
        let U' := U + powMulAcc L L bs
        have h1 : (2 * S) * pow25 U' < (25 * (U' : Int) * (-bU'.2.1 - bU'.2.2)) * pow25 U' :=
          Int.mul_lt_mul_of_pos_right hg4 hDU'
        have h2 : (25 * (U' : Int)) * ((-bU'.2.1 - bU'.2.2) * pow25 U') ≤
            (25 * (U' : Int)) * (S * (-(gPow U').2)) :=
          Int.mul_le_mul_of_nonneg_left (by dsimp [U']; grind) (by omega)
        have hComb : (2 * pow25 U') * S < (25 * (U' : Int) * (-(gPow U').2)) * S := by dsimp [U'] at *; grind
        exact int_cancel_pos_right hS hComb
      have hSemiMargin : 2 ≤ a → 20 * pow25 L < 175 * ((a - 1 : Nat) : Int) * (L : Int) * (gPow L).2 := by
        intro ha2
        have hg5' : 20 * S < 175 * ((a - 1 : Nat) : Int) * (L : Int) * (bL.2.1 - bL.2.2) := by
          rcases hg5 with hlt2 | hgt20
          · omega
          · exact hgt20
        have h1 : (20 * S) * pow25 L < (175 * ((a - 1 : Nat) : Int) * (L : Int) * (bL.2.1 - bL.2.2)) * pow25 L :=
          Int.mul_lt_mul_of_pos_right hg5' hDL
        have h2 : (175 * ((a - 1 : Nat) : Int) * (L : Int)) * ((bL.2.1 - bL.2.2) * pow25 L) ≤
            (175 * ((a - 1 : Nat) : Int) * (L : Int)) * (S * (gPow L).2) :=
          Int.mul_le_mul_of_nonneg_left hyLlo
            (Int.mul_nonneg (by omega) (by have := hSB.2.1; omega))
        have hComb : (20 * pow25 L) * S < (175 * ((a - 1 : Nat) : Int) * (L : Int) * (gPow L).2) * S := by grind
        exact int_cancel_pos_right hS hComb
      obtain ⟨hSB', hPos'⟩ := sb_jump_upper_and_pos ha1 hSB hPos hCos7 hGuard hEnd hEndMargin hSemiMargin
      rw [← hPowVal] at hSB' hPos'
      exact ⟨hvU', hvL, hSB', hPos'⟩
    · contradiction

theorem sbExecChain_sound (S : Int) (hS : 0 < S) :
    ∀ (cmds : List (Bool × List Bool)) (st st' : SBState),
      SBStateValid S st → sbExecChain S st cmds = some st' → SBStateValid S st'
  | [], st, st', hv, hEq => by injection hEq with h; rw [← h]; exact hv
  | cmd :: rest, st, st', hv, hEq => by
      unfold sbExecChain at hEq
      cases hStep : sbExecStep S st cmd with
      | none => rw [hStep] at hEq; contradiction
      | some mid =>
          rw [hStep] at hEq
          exact sbExecChain_sound S hS rest mid st' (sbExecStep_sound S hS hv hStep) hEq

/-! ## 6. Inhomogeneous Variant C Anchored Block Soundness -/

def rotX (n : Nat) : Int := 5 * (gPow n).1 + 12 * (gPow n).2
def rotY (n : Nat) : Int := 5 * (gPow n).2 - 12 * (gPow n).1

theorem rot_norm_sq (n : Nat) : (rotX n) ^ 2 + (rotY n) ^ 2 = (13 * pow25 n) ^ 2 := by
  unfold rotX rotY
  have h := gPow_norm_sq n
  grind

theorem rot_comp_le (n : Nat) :
    intAbs (rotX n) ≤ 13 * pow25 n ∧ intAbs (rotY n) ≤ 13 * pow25 n := by
  have hD0 : 0 ≤ 13 * pow25 n := by have := pow25_pos n; omega
  have hAbsSq : ∀ x : Int, (intAbs x) ^ 2 = x ^ 2 := by intro x; unfold intAbs; split <;> grind
  have hNorm := rot_norm_sq n
  constructor
  · apply (nonneg_le_iff_sq_le (intAbs_nonneg _) hD0).mpr
    rw [hAbsSq]; have := int_sq_nonneg (rotY n); omega
  · apply (nonneg_le_iff_sq_le (intAbs_nonneg _) hD0).mpr
    rw [hAbsSq]; have := int_sq_nonneg (rotX n); omega

theorem rot_sub_identities {a b : Nat} (hle : b ≤ a) :
    169 * (gPow (a - b)).1 * (pow25 b) ^ 2 = rotX a * rotX b + rotY a * rotY b ∧
    169 * (gPow (a - b)).2 * (pow25 b) ^ 2 = rotY a * rotX b - rotX a * rotY b := by
  obtain ⟨hA, hC⟩ := gPow_sub hle
  unfold rotX rotY
  constructor <;> grind

theorem variantC_nonpos_necessary {n : Nat} (hNonpos : variantCCF n ≤ 0) :
    0 < rotX n ∧ rotY n < 0 ∧ (25 * (n : Int) + 25) * (-rotY n) ≤ 26 * pow25 n := by
  unfold variantCCF at hNonpos
  dsimp only at hNonpos
  have hFold : (25 * (n : Int) + 25) * (13 * pow25 n - (5 * (gPow n).1 + 12 * (gPow n).2)) +
      (5 * (gPow n).2 - 12 * (gPow n).1) =
      (25 * (n : Int) + 25) * (13 * pow25 n - rotX n) + rotY n := rfl
  rw [hFold] at hNonpos
  have hD : 0 < pow25 n := pow25_pos n
  obtain ⟨hXle, hYle⟩ := rot_comp_le n
  have hXhi : rotX n ≤ 13 * pow25 n := by unfold intAbs at hXle; split at hXle <;> omega
  have hYlo : -(13 * pow25 n) ≤ rotY n := by unfold intAbs at hYle; split at hYle <;> omega
  have hYne : rotY n ≠ 0 := rotY_ne_zero n
  have hXpos : 0 < rotX n := by
    by_cases hx : 0 < rotX n
    · exact hx
    · have h1 : 13 * pow25 n ≤ 13 * pow25 n - rotX n := by omega
      have h2 : 25 * (13 * pow25 n) ≤ (25 * (n : Int) + 25) * (13 * pow25 n - rotX n) :=
        int_mul_le_mul_nonneg (by omega) (by omega) (by omega) h1
      omega
  have hYneg : rotY n < 0 := by
    by_cases hy : rotY n < 0
    · exact hy
    · have h1 : 0 ≤ (25 * (n : Int) + 25) * (13 * pow25 n - rotX n) :=
        Int.mul_nonneg (by omega) (by omega)
      omega
  refine ⟨hXpos, hYneg, ?_⟩
  have hNorm := rot_norm_sq n
  have hId : (13 * pow25 n + rotX n) * ((25 * (n : Int) + 25) * (13 * pow25 n - rotX n) + rotY n) =
      (-rotY n) * ((25 * (n : Int) + 25) * (-rotY n) - (13 * pow25 n + rotX n)) := by grind
  have hLhsNonpos : (13 * pow25 n + rotX n) * ((25 * (n : Int) + 25) * (13 * pow25 n - rotX n) + rotY n) ≤ 0 :=
    Int.mul_nonpos_of_nonneg_of_nonpos (by omega) hNonpos
  rw [hId] at hLhsNonpos
  by_cases hBound : (25 * (n : Int) + 25) * (-rotY n) ≤ 26 * pow25 n
  · exact hBound
  · have hPos : 0 < (-rotY n) * ((25 * (n : Int) + 25) * (-rotY n) - (13 * pow25 n + rotX n)) :=
      Int.mul_pos (by omega) (by omega)
    omega

theorem variantC_ball_bounds (S : Int) (hS : 0 < S) (n0 : Nat) (b : ComplexBall) (hv : BallValid S n0 b) :
    (5 * b.1 + 12 * b.2.1 - 17 * b.2.2) * pow25 n0 ≤ S * rotX n0 ∧
    S * rotX n0 ≤ (5 * b.1 + 12 * b.2.1 + 17 * b.2.2) * pow25 n0 ∧
    (5 * b.2.1 - 12 * b.1 - 17 * b.2.2) * pow25 n0 ≤ S * rotY n0 ∧
    S * rotY n0 ≤ (5 * b.2.1 - 12 * b.1 + 17 * b.2.2) * pow25 n0 ∧
    S * intAbs (rotY n0) ≤ (intAbs (5 * b.2.1 - 12 * b.1) + 17 * b.2.2) * pow25 n0 := by
  have _ := hS
  have hr0 : 0 ≤ b.2.2 := hv.1
  have hD0 : 0 ≤ pow25 n0 := Int.le_of_lt (pow25_pos n0)
  obtain ⟨hxLo, hxHi⟩ := ball_x_bounds hv
  obtain ⟨hyLo, hyHi⟩ := ball_y_bounds hv
  have hYlo : (5 * b.2.1 - 12 * b.1 - 17 * b.2.2) * pow25 n0 ≤ S * rotY n0 := by unfold rotY; grind
  have hYhi : S * rotY n0 ≤ (5 * b.2.1 - 12 * b.1 + 17 * b.2.2) * pow25 n0 := by unfold rotY; grind
  refine ⟨by unfold rotX; grind, by unfold rotX; grind, hYlo, hYhi, ?_⟩
  have hSAbs : S * intAbs (rotY n0) = intAbs (S * rotY n0) := by
    rw [intAbs_mul]
    have hs : intAbs S = S := by unfold intAbs; split <;> omega
    rw [hs]
  rw [hSAbs]
  let cMid := 5 * b.2.1 - 12 * b.1
  let D := pow25 n0
  have hDiffLe : intAbs (S * rotY n0 - cMid * D) ≤ 17 * b.2.2 * D := by
    dsimp [cMid, D]
    unfold intAbs
    split <;> grind
  have hTri : intAbs (S * rotY n0) ≤ intAbs (S * rotY n0 - cMid * D) + intAbs (cMid * D) := by
    have heq : S * rotY n0 = (S * rotY n0 - cMid * D) + cMid * D := by omega
    conv => lhs; rw [heq]
    exact intAbs_add_le _ _
  have hMidAbs : intAbs (cMid * D) = intAbs cMid * D := by
    rw [intAbs_mul]
    have hd : intAbs D = D := by unfold intAbs; split <;> dsimp [D] at * <;> omega
    rw [hd]
  rw [hMidAbs] at hTri
  dsimp [cMid, D] at hTri hDiffLe
  grind

theorem variantC_sign_of_ball (S : Int) (hS : 0 < S) (n0 : Nat) (b : ComplexBall) (hv : BallValid S n0 b) :
    ((0 < (25 * (n0 : Int) + 25) * (13 * S - (5 * b.1 + 12 * b.2.1 + 17 * b.2.2)) +
        (5 * b.2.1 - 12 * b.1 - 17 * b.2.2)) → 0 < variantCCF n0) ∧
    (((25 * (n0 : Int) + 25) * (13 * S - (5 * b.1 + 12 * b.2.1 - 17 * b.2.2)) +
        (5 * b.2.1 - 12 * b.1 + 17 * b.2.2) < 0) → variantCCF n0 < 0) := by
  obtain ⟨hXlo, hXhi, hYlo, hYhi, _⟩ := variantC_ball_bounds S hS n0 b hv
  have hD : 0 < pow25 n0 := pow25_pos n0
  have hFold : variantCCF n0 = (25 * (n0 : Int) + 25) * (13 * pow25 n0 - rotX n0) + rotY n0 := rfl
  rw [hFold]
  have hK0 : 0 ≤ 25 * (n0 : Int) + 25 := by omega
  constructor
  · intro hPosCert
    have h1 : (25 * (n0 : Int) + 25) * ((13 * S - (5 * b.1 + 12 * b.2.1 + 17 * b.2.2)) * pow25 n0) ≤
        (25 * (n0 : Int) + 25) * (S * (13 * pow25 n0 - rotX n0)) :=
      Int.mul_le_mul_of_nonneg_left (by grind) hK0
    have h2 : 0 < ((25 * (n0 : Int) + 25) * (13 * S - (5 * b.1 + 12 * b.2.1 + 17 * b.2.2)) +
        (5 * b.2.1 - 12 * b.1 - 17 * b.2.2)) * pow25 n0 := Int.mul_pos hPosCert hD
    have h3 : 0 < S * ((25 * (n0 : Int) + 25) * (13 * pow25 n0 - rotX n0) + rotY n0) := by grind
    by_cases hAns : 0 < (25 * (n0 : Int) + 25) * (13 * pow25 n0 - rotX n0) + rotY n0
    · exact hAns
    · have hle : S * ((25 * (n0 : Int) + 25) * (13 * pow25 n0 - rotX n0) + rotY n0) ≤ 0 :=
        Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt hS) (by omega)
      omega
  · intro hNegCert
    have h1 : (25 * (n0 : Int) + 25) * (S * (13 * pow25 n0 - rotX n0)) ≤
        (25 * (n0 : Int) + 25) * ((13 * S - (5 * b.1 + 12 * b.2.1 - 17 * b.2.2)) * pow25 n0) :=
      Int.mul_le_mul_of_nonneg_left (by grind) hK0
    have h2 : ((25 * (n0 : Int) + 25) * (13 * S - (5 * b.1 + 12 * b.2.1 - 17 * b.2.2)) +
        (5 * b.2.1 - 12 * b.1 + 17 * b.2.2)) * pow25 n0 < 0 * pow25 n0 :=
      Int.mul_lt_mul_of_pos_right hNegCert hD
    have h3 : S * ((25 * (n0 : Int) + 25) * (13 * pow25 n0 - rotX n0) + rotY n0) < 0 := by grind
    by_cases hAns : (25 * (n0 : Int) + 25) * (13 * pow25 n0 - rotX n0) + rotY n0 < 0
    · exact hAns
    · have hge : 0 ≤ S * ((25 * (n0 : Int) + 25) * (13 * pow25 n0 - rotX n0) + rotY n0) :=
        Int.mul_nonneg (Int.le_of_lt hS) (by omega)
      omega

theorem variantC_anchor_block_sound (S : Int) (hS : 0 < S)
    {st : SBState} (hvSt : SBStateValid S st)
    (Lb Rb n0 : Nat) (bn0 : ComplexBall) (hvn0 : BallValid S n0 bn0)
    (hLb1 : 1 ≤ Lb)
    (hSpanL : n0 < Lb + (st.1 + st.2.1))
    (hSpanR : Rb < n0 + (st.1 + st.2.1))
    (hRotX : 39 * S < 4 * (5 * bn0.1 + 12 * bn0.2.1 - 17 * bn0.2.2))
    (M_lo : Int)
    (hMU : M_lo ≤ -st.2.2.1.2.1 - st.2.2.1.2.2)
    (hML : M_lo ≤ st.2.2.2.2.1 - st.2.2.2.2.2)
    (hBudget : 26 * S + (25 * (Lb : Int) + 25) * (intAbs (5 * bn0.2.1 - 12 * bn0.1) + 17 * bn0.2.2) <
        13 * (25 * (Lb : Int) + 25) * M_lo) :
    ∀ n : Nat, Lb ≤ n → n ≤ Rb → n ≠ n0 → 0 < variantCCF n := by
  rcases st with ⟨U, L, bU, bL⟩
  obtain ⟨hvU, hvL, hSB, _⟩ := hvSt
  dsimp only at hSpanL hSpanR hMU hML hvU hvL hSB
  obtain ⟨hX0lo, _, _, _, hY0abs⟩ := variantC_ball_bounds S hS n0 bn0 hvn0
  obtain ⟨hyUlo, _⟩ := ball_y_bounds hvU
  obtain ⟨hyLlo, _⟩ := ball_y_bounds hvL
  intro n hLbn hRbn hNe
  by_cases hPos : 0 < variantCCF n
  · exact hPos
  · have hNonposN : variantCCF n ≤ 0 := by omega
    obtain ⟨hXnPos, hYnNeg, hYnBound⟩ := variantC_nonpos_necessary hNonposN
    have hDn : 0 < pow25 n := pow25_pos n
    have hDn0 : 0 < pow25 n0 := pow25_pos n0
    have hKLb : 50 ≤ 25 * (Lb : Int) + 25 := by omega
    have hYnLb : (25 * (Lb : Int) + 25) * (-rotY n) ≤ 26 * pow25 n :=
      Int.le_trans (Int.mul_le_mul_of_nonneg_right (by omega) (by omega)) hYnBound
    -- From 50 * (-rotY n) <= 26 * D_n, (-rotY n) < D_n, and rotX(n)^2 + rotY(n)^2 = 169 D_n^2 => 2 * rotX n > 13 * D_n
    have hYnSmall : -rotY n < pow25 n := by
      have h1 : 50 * (-rotY n) ≤ (25 * (Lb : Int) + 25) * (-rotY n) :=
        Int.mul_le_mul_of_nonneg_right hKLb (by omega)
      omega
    have hXnHalf : 13 * pow25 n < 2 * rotX n := by
      apply (nonneg_lt_iff_sq_lt (by omega) (by omega)).mpr
      have hN := rot_norm_sq n
      have hY2 : (-rotY n) ^ 2 < (pow25 n) ^ 2 :=
        (nonneg_lt_iff_sq_lt (by omega) (Int.le_of_lt hDn)).mp hYnSmall
      grind
    -- From 39 * S < 4 * rotX_lo, 39 * D_{n0} < 4 * rotX n0
    have hXn0Lo : 39 * pow25 n0 < 4 * rotX n0 := by
      have h1 : (39 * S) * pow25 n0 < (4 * (5 * bn0.1 + 12 * bn0.2.1 - 17 * bn0.2.2)) * pow25 n0 :=
        Int.mul_lt_mul_of_pos_right hRotX hDn0
      have h2 : 4 * ((5 * bn0.1 + 12 * bn0.2.1 - 17 * bn0.2.2) * pow25 n0) ≤ 4 * (S * rotX n0) :=
        Int.mul_le_mul_of_nonneg_left hX0lo (by omega)
      have hComb : (39 * pow25 n0) * S < (4 * rotX n0) * S := by grind
      exact int_cancel_pos_right hS hComb
    obtain ⟨_, hY0le13⟩ := rot_comp_le n0
    -- Dot product rotX n * rotX n0 + rotY n * rotY n0 > 0
    have hDotPos : 0 < rotX n * rotX n0 + rotY n * rotY n0 := by
      have hpX : (13 * pow25 n) * (39 * pow25 n0) < (2 * rotX n) * (4 * rotX n0) :=
        int_mul_lt_mul_pos (by omega) (by omega) hXnHalf (Int.le_of_lt hXn0Lo)
      have hAbsProd : intAbs (rotY n * rotY n0) ≤ pow25 n * (13 * pow25 n0) := by
        rw [intAbs_mul]
        have haYn : intAbs (rotY n) = -rotY n := by unfold intAbs; split <;> omega
        rw [haYn]
        exact int_mul_le_mul_nonneg (by omega) (intAbs_nonneg _) (Int.le_of_lt hYnSmall) hY0le13
      have hProdLo : -(13 * pow25 n * pow25 n0) ≤ rotY n * rotY n0 := by
        unfold intAbs at hAbsProd; split at hAbsProd <;> grind
      have hPosD : 0 < pow25 n * pow25 n0 := Int.mul_pos hDn hDn0
      grind
    -- Cross product bound: |rotY n * rotX n0 - rotX n * rotY n0| <= (-rotY n) * (13 D_{n0}) + (13 D_n) * |rotY n0|
    obtain ⟨hXnle13, _⟩ := rot_comp_le n
    obtain ⟨hXn0le13, _⟩ := rot_comp_le n0
    have hXnHi : rotX n ≤ 13 * pow25 n := by unfold intAbs at hXnle13; split at hXnle13 <;> omega
    have hXn0Hi : rotX n0 ≤ 13 * pow25 n0 := by unfold intAbs at hXn0le13; split at hXn0le13 <;> omega
    -- Symmetric Δ = |n - n0| via helper on (a, b) with b < a < b + (U + L)
    have hDeltaCore : ∀ (a b : Nat), b < a → a < b + (U + L) →
        0 < rotX a * rotX b + rotY a * rotY b →
        intAbs (rotY a * rotX b - rotX a * rotY b) ≤
          13 * ((-rotY n) * pow25 n0 + pow25 n * intAbs (rotY n0)) →
        pow25 n * pow25 n0 = pow25 (a - b) * (pow25 b) ^ 2 → False := by
      intro a b hba habSpan hDotab hCrossab hPowab
      let Δ := a - b
      have hΔ1 : 1 ≤ Δ := by omega
      have hΔlt : Δ < U + L := by omega
      obtain ⟨hSubA, hSubC⟩ := rot_sub_identities (Nat.le_of_lt hba)
      have hDb : 0 < pow25 b := pow25_pos b
      have hDb2 : 0 < (pow25 b) ^ 2 := by
        have h2 : (pow25 b) ^ 2 = pow25 b * pow25 b := by grind
        rw [h2]; exact Int.mul_pos hDb hDb
      have hAΔ : 0 ≤ (gPow Δ).1 := by
        have h1 : 0 < 169 * (gPow Δ).1 * (pow25 b) ^ 2 := by dsimp [Δ]; rw [hSubA]; exact hDotab
        by_cases ha : 0 ≤ (gPow Δ).1
        · exact ha
        · have hneg : (169 * (gPow Δ).1) * (pow25 b) ^ 2 ≤ 0 :=
            Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (Int.le_of_lt hDb2)
          grind
      have hDΔ : 0 < pow25 Δ := pow25_pos Δ
      have hAbsSubC : 169 * intAbs (gPow Δ).2 * (pow25 b) ^ 2 =
          intAbs (rotY a * rotX b - rotX a * rotY b) := by
        have h := congrArg intAbs hSubC
        rw [intAbs_mul] at h
        have haDb2 : intAbs ((pow25 b) ^ 2) = (pow25 b) ^ 2 := by unfold intAbs; split <;> omega
        have ha169 : intAbs (169 * (gPow (a - b)).2) = 169 * intAbs (gPow (a - b)).2 := by
          rw [intAbs_mul]; rfl
        rw [ha169, haDb2] at h
        exact h
      have hC13 : 13 * intAbs (gPow Δ).2 * (pow25 b) ^ 2 ≤
          (-rotY n) * pow25 n0 + pow25 n * intAbs (rotY n0) := by
        rw [← hAbsSubC] at hCrossab
        exact int_cancel_le_pos_right (by decide : (0 : Int) < 13) (by grind)
      let K := 25 * (Lb : Int) + 25
      let Y0hi := intAbs (5 * bn0.2.1 - 12 * bn0.1) + 17 * bn0.2.2
      have hKpos : 0 < K := by dsimp [K]; omega
      have hScaled1 : (K * S) * (13 * intAbs (gPow Δ).2 * (pow25 b) ^ 2) ≤
          S * ((K * (-rotY n)) * pow25 n0) + K * (pow25 n * (S * intAbs (rotY n0))) := by
        have hm := Int.mul_le_mul_of_nonneg_left hC13 (Int.le_of_lt (Int.mul_pos hKpos hS))
        grind
      have hPart1 : S * ((K * (-rotY n)) * pow25 n0) ≤ 26 * S * (pow25 n * pow25 n0) := by
        have hm := Int.mul_le_mul_of_nonneg_left
          (Int.mul_le_mul_of_nonneg_right hYnLb (Int.le_of_lt hDn0)) (Int.le_of_lt hS)
        grind
      have hPart2 : K * (pow25 n * (S * intAbs (rotY n0))) ≤ K * Y0hi * (pow25 n * pow25 n0) := by
        have hm := Int.mul_le_mul_of_nonneg_left
          (Int.mul_le_mul_of_nonneg_left hY0abs (Int.le_of_lt hDn)) (Int.le_of_lt hKpos)
        grind
      have hPowΔ : pow25 n * pow25 n0 = pow25 Δ * (pow25 b) ^ 2 := hPowab
      rw [hPowΔ] at hPart1 hPart2
      have hScaled2 : (13 * K * (S * intAbs (gPow Δ).2)) * (pow25 b) ^ 2 ≤
          ((26 * S + K * Y0hi) * pow25 Δ) * (pow25 b) ^ 2 := by grind
      have hCancelDb2 := int_cancel_le_pos_right hDb2 hScaled2
      have hBudgetStrict : (26 * S + K * Y0hi) * pow25 Δ < (13 * K * M_lo) * pow25 Δ :=
        Int.mul_lt_mul_of_pos_right (by dsimp [K, Y0hi]; exact hBudget) hDΔ
      have hCombM : (S * intAbs (gPow Δ).2) * (13 * K) < (M_lo * pow25 Δ) * (13 * K) := by grind
      have hLtM : S * intAbs (gPow Δ).2 < M_lo * pow25 Δ :=
        int_cancel_pos_right (by omega) hCombM
      have hCne0 : (gPow Δ).2 ≠ 0 := gPow_im_ne_zero hΔ1
      have hDU : 0 < pow25 U := pow25_pos U
      have hDL : 0 < pow25 L := pow25_pos L
      by_cases hCneg : (gPow Δ).2 < 0
      · have hSB1 := (hSB.2.2.2.2.2.2.1 Δ hΔ1 hΔlt hAΔ).1 hCneg
        have haΔ : intAbs (gPow Δ).2 = -(gPow Δ).2 := by unfold intAbs; split <;> omega
        rw [haΔ] at hLtM
        have hMtoU : M_lo * pow25 U ≤ S * (-(gPow U).2) := by
          have hm1 : M_lo * pow25 U ≤ (-bU.2.1 - bU.2.2) * pow25 U :=
            Int.mul_le_mul_of_nonneg_right hMU (Int.le_of_lt hDU)
          grind
        have hP1 : (S * (-(gPow Δ).2)) * pow25 U < (M_lo * pow25 Δ) * pow25 U :=
          Int.mul_lt_mul_of_pos_right hLtM hDU
        have hP2 : (M_lo * pow25 U) * pow25 Δ ≤ (S * (-(gPow U).2)) * pow25 Δ :=
          Int.mul_le_mul_of_nonneg_right hMtoU (Int.le_of_lt hDΔ)
        have hP3 : (-(gPow Δ).2 * pow25 U) * S < (-(gPow U).2 * pow25 Δ) * S := by grind
        have hContra := int_cancel_pos_right hS hP3
        omega
      · have hCpos : 0 < (gPow Δ).2 := by omega
        have hSB2 := (hSB.2.2.2.2.2.2.1 Δ hΔ1 hΔlt hAΔ).2 hCpos
        have haΔ : intAbs (gPow Δ).2 = (gPow Δ).2 := by unfold intAbs; split <;> omega
        rw [haΔ] at hLtM
        have hMtoL : M_lo * pow25 L ≤ S * (gPow L).2 := by
          have hm1 : M_lo * pow25 L ≤ (bL.2.1 - bL.2.2) * pow25 L :=
            Int.mul_le_mul_of_nonneg_right hML (Int.le_of_lt hDL)
          grind
        have hP1 : (S * (gPow Δ).2) * pow25 L < (M_lo * pow25 Δ) * pow25 L :=
          Int.mul_lt_mul_of_pos_right hLtM hDL
        have hP2 : (M_lo * pow25 L) * pow25 Δ ≤ (S * (gPow L).2) * pow25 Δ :=
          Int.mul_le_mul_of_nonneg_right hMtoL (Int.le_of_lt hDΔ)
        have hP3 : ((gPow Δ).2 * pow25 L) * S < ((gPow L).2 * pow25 Δ) * S := by grind
        have hContra := int_cancel_pos_right hS hP3
        omega
    have hCrossBound : ∀ (x1 y1 x2 y2 : Int),
        intAbs (y1 * x2 - x1 * y2) ≤ intAbs y1 * intAbs x2 + intAbs x1 * intAbs y2 := by
      intro x1 y1 x2 y2
      have h := intAbs_sub_le (y1 * x2) (x1 * y2)
      rw [intAbs_mul, intAbs_mul] at h; exact h
    have haYn : intAbs (rotY n) = -rotY n := by unfold intAbs; split <;> omega
    by_cases hOrd : n0 < n
    · apply False.elim (hDeltaCore n n0 hOrd (by omega) hDotPos ?_ ?_)
      · have hc := hCrossBound (rotX n) (rotY n) (rotX n0) (rotY n0)
        rw [haYn] at hc
        have hm1 : (-rotY n) * intAbs (rotX n0) ≤ (-rotY n) * (13 * pow25 n0) :=
          Int.mul_le_mul_of_nonneg_left hXn0le13 (by omega)
        have hm2 : intAbs (rotX n) * intAbs (rotY n0) ≤ (13 * pow25 n) * intAbs (rotY n0) :=
          Int.mul_le_mul_of_nonneg_right hXnle13 (intAbs_nonneg _)
        grind
      · have heq : (n - n0) + n0 = n := Nat.sub_add_cancel (Nat.le_of_lt hOrd)
        have hp := pow25_add (n - n0) n0
        rw [heq] at hp; rw [hp]; grind
    · have hOrd2 : n < n0 := by omega
      apply False.elim (hDeltaCore n0 n hOrd2 (by omega) (by grind) ?_ ?_)
      · have hc := hCrossBound (rotX n0) (rotY n0) (rotX n) (rotY n)
        rw [haYn] at hc
        have hm1 : intAbs (rotY n0) * intAbs (rotX n) ≤ intAbs (rotY n0) * (13 * pow25 n) :=
          Int.mul_le_mul_of_nonneg_left hXnle13 (intAbs_nonneg _)
        have hm2 : intAbs (rotX n0) * (-rotY n) ≤ (13 * pow25 n0) * (-rotY n) :=
          Int.mul_le_mul_of_nonneg_right hXn0le13 (by omega)
        grind
      · have heq : (n0 - n) + n = n0 := Nat.sub_add_cancel (Nat.le_of_lt hOrd2)
        have hp := pow25_add (n0 - n) n
        rw [heq] at hp; rw [hp]; grind

end SkolemSpecBridge.Minimality
