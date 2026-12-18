module

import MinimalityData

/-!
# Verified Solution Discharging All Eight Skolem Specification & Audit Challenges (`Solution.lean`)

Public definitions match `Challenge.lean` byte-for-byte up to the first theorem header, and all
eight challenge theorems are proved with zero `sorry`, zero custom axioms outside standard Lean
foundations, and zero `native_decide`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace SkolemSpecBridge

/-- Finite integer sum `∑_{i < N} f(i)` over `Fin N`, matching `Finset.univ.sum` without
importing Mathlib's totalized algebra hierarchy into the trusted specification boundary. -/
def finSumInt : (N : Nat) → (Fin N → Int) → Int
  | 0, _ => 0
  | N + 1, f => f ⟨0, Nat.zero_lt_succ N⟩ + finSumInt N (fun i => f i.succ)

/-- Order-reversing involution `i ↦ N - 1 - i` on `Fin N` (`Fin.rev`), written with an explicit
arithmetic proof term so zero module-private `_proof` constants enter the comparator boundary. -/
def finRev {N : Nat} (i : Fin N) : Fin N :=
  ⟨N - 1 - i.val,
    Nat.lt_of_le_of_lt (Nat.sub_le (N - 1) i.val)
      (Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le i.val) i.isLt) Nat.one_pos)⟩

/-- Tail-recursive `k`-fold state iteration `(f^[k]) x`, definitionally identical to `Nat.iterate`. -/
def iterStep {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | k + 1, x => iterStep f k (f x)

/-- Convention A shift-register step (`SkolemProblem.lean`, line 20):
`u_{k+N} = ∑_{i=0}^{N-1} c_i * u_{k + N - 1 - i}`. -/
def recStep (N : Nat) (c : Fin N → Int) (s : Fin N → Int) : Fin N → Int :=
  fun j =>
    if h : j.val + 1 < N then s ⟨j.val + 1, h⟩
    else finSumInt N (fun i => c i * s (finRev i))

/-- Convention A integer linear recurrence evaluation (`SkolemProblem.lean`, line 23). -/
def recSeq (N : Nat) (c u0 : Fin N → Int) (k : Nat) : Int :=
  if h : 0 < N then iterStep (recStep N c) k u0 ⟨0, h⟩ else 0

/-- List-parameterized Convention A recurrence (`SkolemProblem.lean`, line 30). -/
def recSeqList (c u0 : List Int) (k : Nat) : Int :=
  recSeq c.length (fun i => c[i.val]'i.isLt) (fun i => u0.getD i.val 0) k

/-- Effective first-zero index bound specification (`SkolemProblem.lean`, line 26). -/
def SkolemBound (B : Nat → Nat → Nat) : Prop :=
  ∀ (N M : Nat) (c u0 : Fin N → Int),
    (∀ i, (c i).natAbs ≤ M) → (∀ i, (u0 i).natAbs ≤ M) →
    (∃ k, recSeq N c u0 k = 0) → ∃ k ≤ B N M, recSeq N c u0 k = 0

/-- Eventual periodicity of the zero set mod `L` strictly above threshold `B`
(`SkolemProblem.lean`, line 69). -/
def ZerosPeriodicFrom (f : Nat → Int) (L B : Nat) : Prop :=
  ∀ k k', B < k → B < k' → k % L = k' % L → (f k = 0 ↔ f k' = 0)

/-- Uniform eventual periodicity of zeros across all order-`N`, height-`M` recurrences
(`SkolemProblem.lean`, line 84). -/
def SkolemZerosPeriodic (P : Nat → Nat) (B : Nat → Nat → Nat) : Prop :=
  ∀ (N M : Nat) (c u0 : Fin N → Int),
    (∀ i, (c i).natAbs ≤ M) → (∀ i, (u0 i).natAbs ≤ M) →
    0 < P N ∧ ZerosPeriodicFrom (recSeq N c u0) (P N) (B N M)

/-- Sum of an integer list (`List.sum`). -/
def listSumInt : List Int → Int
  | [] => 0
  | x :: xs => x + listSumInt xs

/-- Convention B shift-register step (`SkolemProblem.lean`, line 142 & `SkolemPositivity.lean`, line 49):
`u_{k+N} = ∑_{i=0}^{N-1} a_i * u_{k + i}`. -/
def recurrenceStep (a w : List Int) : List Int :=
  w.tail ++ [listSumInt (List.zipWith (· * ·) a w)]

/-- Convention B list recurrence evaluation (`SkolemProblem.lean`, line 144). -/
def listRecurrence (a init : List Int) (m : Nat) : Int :=
  (iterStep (recurrenceStep a) m init).headD 0

/-- Maximum absolute value `max_{x ∈ xs} |x|` of an integer list. -/
def maxNatAbsList : List Int → Nat
  | [] => 0
  | x :: xs => Nat.max x.natAbs (maxNatAbsList xs)

/-- Canonical computable height bound `M(c, u0)` for any list pair `(c, u0)`. -/
def pairHeight (c u0 : List Int) : Nat :=
  Nat.max (maxNatAbsList c) (maxNatAbsList u0)

/-- Explicit total Boolean decision procedure testing whether `recSeqList p.1 p.2` ever hits `0`
by scanning indices `0 .. B N M + P N`. -/
def decideHasZero (P : Nat → Nat) (B : Nat → Nat → Nat) (p : List Int × List Int) : Bool :=
  let N := p.1.length
  let M := pairHeight p.1 p.2
  let limit := B N M + P N
  (List.range (limit + 1)).any (fun k => decide (recSeqList p.1 p.2 k = 0))

/-- Explicit total Canonical Skolem–Mahler–Lech Zero-Set Extractor partitioning zeros cleanly
into sporadic zeros `k ≤ B N M` and strictly positive-period arithmetic progressions
`(B N M + 1 + r, P N)` above `B N M`. -/
def canonicalZeroSet (P : Nat → Nat) (B : Nat → Nat → Nat)
    (p : List Int × List Int) : List Nat × List (Nat × Nat) :=
  let N := p.1.length
  let M := pairHeight p.1 p.2
  let B0 := B N M
  let L := P N
  let sporadic : List Nat :=
    (List.range (B0 + 1)).filter (fun k => decide (recSeqList p.1 p.2 k = 0))
  let periodic : List (Nat × Nat) :=
    ((List.range L).filter (fun r => decide (recSeqList p.1 p.2 (B0 + 1 + r) = 0))).map
      (fun r => (B0 + 1 + r, L))
  (sporadic, periodic)

/-- Strengthened Non-Degenerate Reference Specification for Skolem Resolution given `(P, B)`:
1. `SkolemBound (fun N M => B N M + P N)` holds;
2. `decideHasZero P B` is a total, exact Boolean zero-decider for all `List Int × List Int`;
3. `canonicalZeroSet P B` extracts the complete zero set with **strictly positive periods**
   (`0 < prog.2`, eliminating `k % 0 = k` degeneracy) and **disjoint sporadic/periodic support**. -/
def RefCanonicalSkolemResolution (P : Nat → Nat) (B : Nat → Nat → Nat) : Prop :=
  SkolemBound (fun N M => B N M + P N) ∧
  (∀ p : List Int × List Int, decideHasZero P B p = true ↔ ∃ k, recSeqList p.1 p.2 k = 0) ∧
  (∀ p : List Int × List Int,
    (∀ prog ∈ (canonicalZeroSet P B p).2, 0 < prog.2) ∧
    (∀ k ∈ (canonicalZeroSet P B p).1, k ≤ B p.1.length (pairHeight p.1 p.2)) ∧
    (∀ prog ∈ (canonicalZeroSet P B p).2, B p.1.length (pairHeight p.1 p.2) < prog.1) ∧
    (∀ k : Nat,
      recSeqList p.1 p.2 k = 0 ↔
        k ∈ (canonicalZeroSet P B p).1 ∨
        ∃ prog ∈ (canonicalZeroSet P B p).2, prog.1 ≤ k ∧ k % prog.2 = prog.1 % prog.2))

/-- Explicit Order-6 Gaussian-Pythagorean integer recurrence coefficients `a_0 .. a_5` for
characteristic polynomial `P(X) = (X - 25)^2 (X^2 + 14X + 625)^2`. -/
def order6PythagoreanCoeffs : List Int :=
  [-244140625, 8593750, -419375, 37300, -671, 22]

/-- Initial values `u_0 .. u_5` for Variant A (`B_0 = 24`):
`u_n = 25^n * ((25 * n) * (1 - Re(w^n)) + 24 * Im(w^n))` where `w = (-7 + 24i)/25`. -/
def order6PythagoreanInit : List Int :=
  [0, 1376, 49536, 43296, 31078656, 2462811616]

/-- Initial values `u_0 .. u_5` for Variant B (`B_0 = 1`, unit kick):
`u_n = 25^n * ((25 * n) * (1 - Re(w^n)) + Im(w^n))` where `w = (-7 + 24i)/25`. -/
def order6UnitKickInit : List Int :=
  [0, 824, 57264, 280104, 22933344, 2428840984]

/-- Exact Gaussian-integer real/imaginary parts `(Re((-7 + 24i)^n), Im((-7 + 24i)^n))`. -/
def gaussianPythagoreanPow : Nat → Int × Int
  | 0 => (1, 0)
  | n + 1 =>
    let p := gaussianPythagoreanPow n
    (-7 * p.1 - 24 * p.2, 24 * p.1 - 7 * p.2)

/-- Closed-form integer expression `25 * n * (25^n - Re(γ^n)) + 24 * Im(γ^n)` for Variant A (`B_0 = 24`). -/
def order6CriticalClosedForm (n : Nat) : Int :=
  let g := gaussianPythagoreanPow n
  25 * (n : Int) * ((25 : Int) ^ n - g.1) + 24 * g.2

/-- Closed-form integer expression `25 * n * (25^n - Re(γ^n)) + Im(γ^n)` for Variant B (`B_0 = 1`). -/
def order6UnitKickClosedForm (n : Nat) : Int :=
  let g := gaussianPythagoreanPow n
  25 * (n : Int) * ((25 : Int) ^ n - g.1) + g.2

/-- Exact 69-digit first negative index `q_149` of Variant B (`B_0 = 1`), given by the 149th
continued-fraction convergent denominator of `arg(((3 + 4i)/5)^2) / (2π) = 1/4 + arctan(1/7)/π`
(`a_150 = 99 > 25π ≈ 78.54`). -/
def order6UnitKickFirstNegIndex : Nat :=
  927749601576164113377579318566021038628282292796874793041785596155201

/-- Exact 242-digit 497th continued-fraction convergent denominator `q_497` of
`arg(((3 + 4i)/5)^2) / (2π) = 1/4 + arctan(1/7)/π` (`a_498 = 353 > 100π ≈ 314.16`),
for which both `q_497` and the composite non-convergent multiple `2 * q_497` yield
strictly negative values of Variant B (`u_{2 * q_497} < 0`, noted by Joël Ouaknine). -/
def order6UnitKickQ497 : Nat :=
  14007980762919507085728847408816386071513777694525636633256978017958608436114888769318458492081015971364877885989588937161820262687582272552449628448467803922924631981891069180605087338344641480914803445471512499994552182142976782292630783022

/-- Initial values `u_0 .. u_5` for inhomogeneous Variant C (`z_0 = (5 + 12i)/13`),
shifting the phase target off `0` so `u_0 = 188 > 0` while remaining strictly inside
`IsCriticalClass 7` (`A = 13 * 25 = 325`, `|B_1| = 13 < 7 * 325`). -/
def order6VariantCInit : List Int :=
  [188, 3804, 1114044, 26598684, 321724, 23747587164]

/-- Closed-form integer expression
`(25 * n + 25) * (13 * 25^n - (5 * Re(γ^n) + 12 * Im(γ^n))) + (5 * Im(γ^n) - 12 * Re(γ^n))`
for inhomogeneous Variant C (`z_0 = (5 + 12i)/13`). -/
def order6VariantCClosedForm (n : Nat) : Int :=
  let g := gaussianPythagoreanPow n
  (25 * (n : Int) + 25) * (13 * (25 : Int) ^ n - (5 * g.1 + 12 * g.2)) + (5 * g.2 - 12 * g.1)

/-- Exact first negative index `27,513,881` of inhomogeneous Variant C. -/
def order6VariantCFirstNegIndex : Nat :=
  27513881

/-- Exact second negative index `1,563,788,298,087` of inhomogeneous Variant C
(identified by Joël Ouaknine). -/
def order6VariantCSecondNegIndex : Nat :=
  1563788298087

/-- **Challenge Theorem 1 (Constructive Kernel Implication Bridge):**
`SkolemZerosPeriodic P B` constructively implies `RefCanonicalSkolemResolution P B` without
`Classical.choice`. -/
theorem skolem_periodic_implies_canonical_resolution
    (P : Nat → Nat) (B : Nat → Nat → Nat)
    (hPer : SkolemZerosPeriodic P B) :
    RefCanonicalSkolemResolution P B := by
  have hElemLe :
      ∀ (xs : List Int) (i : Nat) (hi : i < xs.length),
        (xs[i]'hi).natAbs ≤ maxNatAbsList xs := by
    intro xs
    induction xs with
    | nil =>
        intro i hi
        exact absurd hi (Nat.not_lt_zero _)
    | cons x tl ih =>
        intro i hi
        cases i with
        | zero =>
            simp [maxNatAbsList]
            exact Nat.le_max_left _ _
        | succ j =>
            have hj : j < tl.length := Nat.lt_of_succ_lt_succ hi
            simp [maxNatAbsList]
            exact Nat.le_trans (ih j hj) (Nat.le_max_right _ _)
  have hGetDLe :
      ∀ (xs : List Int) (i : Nat),
        (xs.getD i 0).natAbs ≤ maxNatAbsList xs := by
    intro xs
    induction xs with
    | nil =>
        intro i
        simp [List.getD, maxNatAbsList]
    | cons x tl ih =>
        intro i
        cases i with
        | zero =>
            simp [List.getD, maxNatAbsList]
            exact Nat.le_max_left _ _
        | succ j =>
            simp [List.getD, maxNatAbsList]
            exact Nat.le_trans (ih j) (Nat.le_max_right _ _)
  have hCoeff : ∀ (c u0 : List Int) (i : Fin c.length),
      (c[i.val]'i.isLt).natAbs ≤ pairHeight c u0 :=
    fun c u0 i => Nat.le_trans (hElemLe c i.val i.isLt) (Nat.le_max_left _ _)
  have hInit : ∀ (c u0 : List Int) (i : Fin c.length),
      (u0.getD i.val 0).natAbs ≤ pairHeight c u0 :=
    fun c u0 i => Nat.le_trans (hGetDLe u0 i.val) (Nat.le_max_right _ _)
  have hModAnchor : ∀ (a k L : Nat), a ≤ k → (a + (k - a) % L) % L = k % L := by
    intro a k L hak
    have hdiv : L * ((k - a) / L) + (k - a) % L = k - a := Nat.div_add_mod (k - a) L
    have hk : k = (a + (k - a) % L) + L * ((k - a) / L) := by omega
    conv => rhs; rw [hk]
    rw [Nat.add_mul_mod_self_left]
  have hAnchorLe : ∀ (a k L : Nat), a ≤ k → a + (k - a) % L ≤ k := by
    intro a k L hak
    have hmod : (k - a) % L ≤ k - a := Nat.mod_le (k - a) L
    omega
  have hBound : SkolemBound (fun N M => B N M + P N) := by
    intro N M c u0 hc hu0 ⟨k, hk⟩
    dsimp only
    by_cases hle : k ≤ B N M
    · exact ⟨k, by omega, hk⟩
    · have hgt : B N M < k := by omega
      obtain ⟨hPpos, hZ⟩ := hPer N M c u0 hc hu0
      let a := B N M + 1
      let r := (k - a) % P N
      let k' := a + r
      have hr : r < P N := Nat.mod_lt (k - a) hPpos
      have hk'le : k' ≤ B N M + P N := by dsimp only [k', a]; omega
      have hk'gt : B N M < k' := by dsimp only [k', a]; omega
      have hmod : k' % P N = k % P N := hModAnchor a k (P N) (by dsimp only [a]; omega)
      have hk'zero : recSeq N c u0 k' = 0 := (hZ k' k hk'gt hgt hmod).mpr hk
      exact ⟨k', hk'le, hk'zero⟩
  refine ⟨hBound, ?_, ?_⟩
  · intro p
    unfold decideHasZero
    simp only [List.any_eq_true, List.mem_range, decide_eq_true_eq]
    constructor
    · rintro ⟨k, _, hk0⟩
      exact ⟨k, hk0⟩
    · intro hex
      obtain ⟨k', hk'le, hk'0⟩ :=
        hBound p.1.length (pairHeight p.1 p.2)
          (fun i => p.1[i.val]'i.isLt)
          (fun i => p.2.getD i.val 0)
          (hCoeff p.1 p.2)
          (hInit p.1 p.2)
          hex
      dsimp only at hk'le ⊢
      exact ⟨k', Nat.lt_succ_of_le hk'le, hk'0⟩
  · intro p
    obtain ⟨hLpos, hZ⟩ :=
      hPer p.1.length (pairHeight p.1 p.2)
        (fun i => p.1[i.val]'i.isLt)
        (fun i => p.2.getD i.val 0)
        (hCoeff p.1 p.2)
        (hInit p.1 p.2)
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro prog hmem
      unfold canonicalZeroSet at hmem
      simp only [List.mem_map, List.mem_filter, List.mem_range] at hmem
      obtain ⟨r, _, hprog⟩ := hmem
      rw [← hprog]
      exact hLpos
    · intro k hmem
      unfold canonicalZeroSet at hmem
      simp only [List.mem_filter, List.mem_range] at hmem
      omega
    · intro prog hmem
      unfold canonicalZeroSet at hmem
      simp only [List.mem_map, List.mem_filter, List.mem_range] at hmem
      obtain ⟨r, _, hprog⟩ := hmem
      rw [← hprog]
      simp only
      omega
    · intro k
      constructor
      · intro hk0
        by_cases hle : k ≤ B p.1.length (pairHeight p.1 p.2)
        · left
          unfold canonicalZeroSet
          simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
          exact ⟨by omega, hk0⟩
        · right
          have hgt : B p.1.length (pairHeight p.1 p.2) < k := by omega
          have hr :
              (k - (B p.1.length (pairHeight p.1 p.2) + 1)) % P p.1.length < P p.1.length :=
            Nat.mod_lt _ hLpos
          have hmod :
              (B p.1.length (pairHeight p.1 p.2) + 1 +
                (k - (B p.1.length (pairHeight p.1 p.2) + 1)) % P p.1.length) % P p.1.length =
                  k % P p.1.length :=
            hModAnchor (B p.1.length (pairHeight p.1 p.2) + 1) k (P p.1.length) (by omega)
          have hle_anchor :
              B p.1.length (pairHeight p.1 p.2) + 1 +
                (k - (B p.1.length (pairHeight p.1 p.2) + 1)) % P p.1.length ≤ k :=
            hAnchorLe (B p.1.length (pairHeight p.1 p.2) + 1) k (P p.1.length) (by omega)
          have hr0 :
              recSeqList p.1 p.2
                (B p.1.length (pairHeight p.1 p.2) + 1 +
                  (k - (B p.1.length (pairHeight p.1 p.2) + 1)) % P p.1.length) = 0 :=
            (hZ _ k (by omega) hgt hmod).mpr hk0
          refine ⟨(B p.1.length (pairHeight p.1 p.2) + 1 +
            (k - (B p.1.length (pairHeight p.1 p.2) + 1)) % P p.1.length, P p.1.length),
            ?_, hle_anchor, hmod.symm⟩
          unfold canonicalZeroSet
          simp only [List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq]
          exact ⟨_, ⟨hr, hr0⟩, rfl⟩
      · rintro (hspor | ⟨prog, hmem, hle_k, hmod_k⟩)
        · unfold canonicalZeroSet at hspor
          simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at hspor
          exact hspor.2
        · unfold canonicalZeroSet at hmem
          simp only [List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq] at hmem
          obtain ⟨r, ⟨_, hr0⟩, hprog⟩ := hmem
          rw [← hprog] at hle_k hmod_k
          simp only at hle_k hmod_k
          exact (hZ k _ (by omega) (by omega) hmod_k).mpr hr0

/-- **Challenge Theorem 2 (Dual-Convention Coefficient-Reversal Isomorphism):**
Alpöge's two recurrence encodings `listRecurrence` and `recSeqList` agree identically under
coefficient reversal `c.reverse` whenever `init.length = c.length`. -/
theorem listRecurrence_reverse_eq_recSeqList
    (c init : List Int) (hlen : init.length = c.length) (k : Nat) :
    listRecurrence c.reverse init k = recSeqList c init k := by
  have hSumAppend : ∀ (xs ys : List Int),
      listSumInt (xs ++ ys) = listSumInt xs + listSumInt ys := by
    intro xs
    induction xs with
    | nil => intro ys; simp [listSumInt]
    | cons x tl ih => intro ys; simp [listSumInt, ih ys, Int.add_assoc]
  have hSumRev : ∀ (xs : List Int), listSumInt xs.reverse = listSumInt xs := by
    intro xs
    induction xs with
    | nil => rfl
    | cons x tl ih =>
        simp [List.reverse_cons, hSumAppend, ih, listSumInt, Int.add_comm]
  have hFinSum : ∀ (N : Nat) (f : Fin N → Int),
      finSumInt N f = listSumInt (List.ofFn f) := by
    intro N
    induction N with
    | zero => intro _; rfl
    | succ m ih =>
        intro f
        rw [finSumInt, List.ofFn_succ, listSumInt, ih]
        rfl
  have hZipRev :
      ∀ (N : Nat) (c0 : List Int) (hc0 : c0.length = N) (s : Fin N → Int),
        List.zipWith (· * ·) c0.reverse (List.ofFn s) =
          (List.ofFn (fun i : Fin N => c0[i.val]'(by omega) * s (finRev i))).reverse := by
    intro N c0 hc0 s
    apply List.ext_getElem
    · simp [hc0]
    · intro j hj1 _
      simp only [List.getElem_zipWith, List.getElem_reverse, List.length_ofFn,
        List.getElem_ofFn, finRev, hc0]
      have hjN : j < N := by
        simp [hc0] at hj1
        exact hj1
      have hidx : N - 1 - (N - 1 - j) = j := by omega
      have hfin : (⟨N - 1 - (N - 1 - j), by omega⟩ : Fin N) = ⟨j, hjN⟩ := by
        ext
        exact hidx
      rw [hfin]
  have hStepOfFn :
      ∀ (N : Nat) (hN : 0 < N) (c0 : List Int) (hc0 : c0.length = N) (s : Fin N → Int),
        recurrenceStep c0.reverse (List.ofFn s) =
          List.ofFn (recStep N (fun i => c0[i.val]'(by omega)) s) := by
    intro N hN c0 hc0 s
    unfold recurrenceStep
    apply List.ext_getElem
    · simp
      omega
    · intro j _ hj2
      simp only [List.length_ofFn] at hj2
      by_cases hjlt : j + 1 < N
      · have htail_len : j < (List.ofFn s).tail.length := by simp; omega
        rw [List.getElem_append_left htail_len]
        simp [List.getElem_tail, List.getElem_ofFn, recStep, hjlt]
      · have htail_len : (List.ofFn s).tail.length ≤ j := by simp; omega
        rw [List.getElem_append_right htail_len]
        have hzero : j - (List.ofFn s).tail.length = 0 := by simp; omega
        simp only [hzero, List.getElem_cons_zero, List.getElem_ofFn, recStep, hjlt, ↓reduceDIte]
        rw [hFinSum, hZipRev N c0 hc0 s, hSumRev]
  have hIterOfFn :
      ∀ (N : Nat) (hN : 0 < N) (c0 : List Int) (hc0 : c0.length = N)
        (m : Nat) (s : Fin N → Int),
        iterStep (recurrenceStep c0.reverse) m (List.ofFn s) =
          List.ofFn (iterStep (recStep N (fun i => c0[i.val]'(by omega))) m s) := by
    intro N hN c0 hc0 m
    induction m with
    | zero => intro _; rfl
    | succ m ih =>
        intro s
        rw [iterStep, iterStep, hStepOfFn N hN c0 hc0 s, ih]
  have hGetDEq :
      ∀ (xs : List Int) (i : Nat) (hi : i < xs.length), xs.getD i 0 = xs[i]'hi := by
    intro xs
    induction xs with
    | nil => intro _ hi; exact absurd hi (Nat.not_lt_zero _)
    | cons _ tl ih =>
        intro i hi
        cases i with
        | zero => rfl
        | succ j => exact ih j (Nat.lt_of_succ_lt_succ hi)
  by_cases hN : 0 < c.length
  · unfold listRecurrence recSeqList recSeq
    simp only [hN, ↓reduceDIte]
    have hinit_ofFn : init = List.ofFn (fun i : Fin c.length => init.getD i.val 0) := by
      apply List.ext_getElem
      · simp [hlen]
      · intro i hi1 _
        simp only [List.getElem_ofFn]
        exact (hGetDEq init i hi1).symm
    conv => lhs; rw [hinit_ofFn]
    rw [hIterOfFn c.length hN c rfl k]
    have hHeadD : ∀ (N : Nat) (h0 : 0 < N) (s : Fin N → Int),
        (List.ofFn s).headD 0 = s ⟨0, h0⟩ := by
      intro N h0 s
      cases N with
      | zero => omega
      | succ m =>
          rw [List.ofFn_succ]
          rfl
    exact hHeadD c.length hN _
  · have hc0 : c.length = 0 := by omega
    have hc_nil : c = [] := List.eq_nil_of_length_eq_zero hc0
    have hinit_nil : init = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hc_nil hinit_nil
    unfold recSeqList recSeq listRecurrence
    simp only [List.length_nil, Nat.lt_irrefl, ↓reduceDIte, List.reverse_nil]
    cases k with
    | zero => rfl
    | succ m =>
        have hEmptyZero : ∀ t : Nat, iterStep (recurrenceStep []) t [0] = [0] := by
          intro t
          induction t with
          | zero => rfl
          | succ t ih =>
              have hstep : recurrenceStep [] [0] = [0] := rfl
              rw [iterStep, hstep, ih]
        have hstep0 : recurrenceStep [] [] = [0] := rfl
        rw [iterStep, hstep0, hEmptyZero m]
        rfl

/-- **Challenge Theorem 3 (Unconditional Order ≤ 1 Skolem Periodicity):**
Every integer linear recurrence of order `N ≤ 1` satisfies `ZerosPeriodicFrom (recSeq N c u0) 1 0`
unconditionally (zeros above `k = 0` are periodic of period `1`). -/
theorem unconditional_order_le_one_periodic
    (N : Nat) (hN : N ≤ 1) (c u0 : Fin N → Int) :
    ZerosPeriodicFrom (recSeq N c u0) 1 0 := by
  have hStepOne : ∀ (c1 s : Fin 1 → Int),
      recStep 1 c1 s ⟨0, by decide⟩ = c1 ⟨0, by decide⟩ * s ⟨0, by decide⟩ := by
    intro c1 s
    change (if h : 0 + 1 < 1 then s ⟨0 + 1, h⟩
      else c1 ⟨0, Nat.zero_lt_succ 0⟩ * s ⟨0, _⟩ + 0) = _
    simp
  have hIterOne : ∀ (c1 : Fin 1 → Int) (m : Nat) (s : Fin 1 → Int),
      iterStep (recStep 1 c1) (m + 1) s ⟨0, by decide⟩ = 0 ↔
        c1 ⟨0, by decide⟩ = 0 ∨ s ⟨0, by decide⟩ = 0 := by
    intro c1 m
    induction m with
    | zero =>
        intro s
        change recStep 1 c1 s ⟨0, by decide⟩ = 0 ↔ _
        rw [hStepOne, Int.mul_eq_zero]
    | succ m ih =>
        intro s
        change iterStep (recStep 1 c1) (m + 1) (recStep 1 c1 s) ⟨0, by decide⟩ = 0 ↔ _
        rw [ih (recStep 1 c1 s), hStepOne, Int.mul_eq_zero]
        constructor
        · rintro (hc | hc | hs)
          · exact Or.inl hc
          · exact Or.inl hc
          · exact Or.inr hs
        · rintro (hc | hs)
          · exact Or.inl hc
          · exact Or.inr (Or.inr hs)
  intro k k' hk hk' _
  match N with
  | 0 => simp [recSeq]
  | 1 =>
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      obtain ⟨m', rfl⟩ : ∃ m', k' = m' + 1 := ⟨k' - 1, by omega⟩
      unfold recSeq
      simp only [Nat.zero_lt_one, ↓reduceDIte]
      rw [hIterOne c m u0, hIterOne c m' u0]
  | n + 2 => omega

/-- **Challenge Theorem 4 (Unconditional Order-2 Signed Cyclic Shift Periodicity):**
Every order-2 recurrence `u_{k+2} = ± u_k` (`c 0 = 0` and `(c 1).natAbs = 1`) has zero-set
period `2` starting immediately above `B = 0` (in fact for all `k, k'`). -/
theorem unconditional_order_two_signed_shift_periodic
    (c u0 : Fin 2 → Int)
    (hc0 : c ⟨0, Nat.zero_lt_succ 1⟩ = 0)
    (hc1 : c ⟨1, Nat.lt_succ_self 1⟩ = 1 ∨ c ⟨1, Nat.lt_succ_self 1⟩ = -1) :
    ZerosPeriodicFrom (recSeq 2 c u0) 2 0 := by
  have hStep0 : ∀ s : Fin 2 → Int, recStep 2 c s ⟨0, by decide⟩ = s ⟨1, by decide⟩ :=
    fun _ => rfl
  have hStep1 : ∀ s : Fin 2 → Int,
      recStep 2 c s ⟨1, by decide⟩ =
        c ⟨0, by decide⟩ * s ⟨1, by decide⟩ + c ⟨1, by decide⟩ * s ⟨0, by decide⟩ := by
    intro s
    change c ⟨0, Nat.zero_lt_succ 1⟩ * s ⟨1, _⟩ + (c ⟨1, _⟩ * s ⟨0, _⟩ + 0) = _
    simp
  have hTwice : ∀ s : Fin 2 → Int,
      recStep 2 c (recStep 2 c s) = fun j => c ⟨1, by decide⟩ * s j := by
    intro s
    funext j
    match j with
    | ⟨0, _⟩ =>
        change recStep 2 c (recStep 2 c s) ⟨0, by decide⟩ = c ⟨1, by decide⟩ * s ⟨0, by decide⟩
        rw [hStep0, hStep1, hc0]
        simp
    | ⟨1, _⟩ =>
        change recStep 2 c (recStep 2 c s) ⟨1, by decide⟩ = c ⟨1, by decide⟩ * s ⟨1, by decide⟩
        rw [hStep1, hStep0, hc0]
        simp
    | ⟨n + 2, h⟩ => omega
  have hScaleStep : ∀ (a : Int) (t : Fin 2 → Int),
      recStep 2 c (fun j => a * t j) = fun j => a * recStep 2 c t j := by
    intro a t
    funext j
    match j with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ =>
        change recStep 2 c (fun j => a * t j) ⟨1, by decide⟩ = a * recStep 2 c t ⟨1, by decide⟩
        rw [hStep1, hStep1, Int.mul_add,
          Int.mul_left_comm a (c ⟨0, by decide⟩),
          Int.mul_left_comm a (c ⟨1, by decide⟩)]
    | ⟨n + 2, h⟩ => omega
  have hScaleIter : ∀ (a : Int) (m : Nat) (t : Fin 2 → Int),
      iterStep (recStep 2 c) m (fun j => a * t j) =
        fun j => a * iterStep (recStep 2 c) m t j := by
    intro a m
    induction m with
    | zero => intro _; rfl
    | succ m ih =>
        intro t
        rw [iterStep, iterStep, hScaleStep, ih]
  have hPeriod : ∀ (q r : Nat) (s : Fin 2 → Int),
      iterStep (recStep 2 c) (r + 2 * q) s ⟨0, by decide⟩ = 0 ↔
        iterStep (recStep 2 c) r s ⟨0, by decide⟩ = 0 := by
    intro q
    induction q with
    | zero => intro r s; simp
    | succ q ih =>
        intro r s
        have h2 : r + 2 * (q + 1) = ((r + 2 * q) + 1) + 1 := by omega
        rw [h2, iterStep, iterStep, ih r, hTwice s,
          hScaleIter (c ⟨1, by decide⟩) r s, Int.mul_eq_zero]
        have hc1_ne : c ⟨1, by decide⟩ ≠ 0 := by
          rcases hc1 with h1 | hm1 <;> omega
        constructor
        · rintro (habs | hz)
          · exact absurd habs hc1_ne
          · exact hz
        · intro hz
          exact Or.inr hz
  intro k k' _ _ hmod
  unfold recSeq
  simp only [Nat.zero_lt_succ, ↓reduceDIte]
  have hk_decomp : k = k % 2 + 2 * (k / 2) := (Nat.mod_add_div k 2).symm
  have hk'_decomp : k' = k' % 2 + 2 * (k' / 2) := (Nat.mod_add_div k' 2).symm
  conv => lhs; rw [hk_decomp]
  conv => rhs; rw [hk'_decomp]
  rw [hPeriod (k / 2) (k % 2) u0, hPeriod (k' / 2) (k' % 2) u0, hmod]

/-- **Challenge Theorem 5 (In-Kernel Paired Order-6 Witness Outside `IsTameClass`):**
Certifies that both Variant A (`B_0 = 24`, with `u_8 = +52,969,170,756,096`) and Variant B
(`B_0 = 1`) are non-degenerate Order-6 integer recurrences (`length = 6 > 5`, `a_0 ≠ 0`), match
their exact Gaussian-Pythagorean closed forms across 12 steps (two full 6-state register turnovers),
satisfy `|γ^n|^2 = 25^(2n)` on the dominant circle of radius `25`, and land strictly inside
Alpöge's excluded critical ratio `|B| < 7 * A` (`24 < 7 * (25 * L)` and `1 < 7 * (25 * L)`) for
every period `L ≥ 1` with `dominantCount = 2 + 2 + 2 = 6`. -/
theorem order6_pythagorean_critical_witness_audit :
    order6PythagoreanInit.length = order6PythagoreanCoeffs.length ∧
    order6UnitKickInit.length = order6PythagoreanCoeffs.length ∧
    order6PythagoreanCoeffs.length = 6 ∧
    ¬ (order6PythagoreanCoeffs.length ≤ 5) ∧
    order6PythagoreanCoeffs.headD 0 ≠ 0 ∧
    (∀ n : Nat, n ≤ 12 →
      listRecurrence order6PythagoreanCoeffs order6PythagoreanInit n =
        order6CriticalClosedForm n) ∧
    (∀ n : Nat, n ≤ 12 →
      listRecurrence order6PythagoreanCoeffs order6UnitKickInit n =
        order6UnitKickClosedForm n) ∧
    listRecurrence order6PythagoreanCoeffs order6PythagoreanInit 8 = 52969170756096 ∧
    (∀ n : Nat,
      (gaussianPythagoreanPow n).1 ^ 2 + (gaussianPythagoreanPow n).2 ^ 2 =
        ((25 : Int) ^ n) ^ 2) ∧
    (2 + 2 + 2 = 6) ∧
    (∀ L : Nat, 1 ≤ L → 0 < 25 * L ∧ 24 < 7 * (25 * L) ∧ 1 < 7 * (25 * L)) := by
  have hSq : ∀ a : Int, a ^ 2 = a * a := fun a => by
    rw [Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.one_mul]
  have hNormStep : ∀ x y : Int,
      (-7 * x - 24 * y) ^ 2 + (24 * x - 7 * y) ^ 2 = 625 * (x ^ 2 + y ^ 2) := by
    intro x y
    rw [hSq (-7 * x - 24 * y), hSq (24 * x - 7 * y), hSq x, hSq y]
    have expand1 :
        (-7 * x - 24 * y) * (-7 * x - 24 * y) =
          49 * (x * x) + 336 * (x * y) + 576 * (y * y) := by
      simp only [Int.sub_eq_add_neg, Int.add_mul, Int.mul_add]
      have t1 : (-7 * x) * (-7 * x) = 49 * (x * x) := by
        rw [Int.mul_assoc, Int.mul_left_comm x (-7) x, ← Int.mul_assoc]; rfl
      have t2 : (-7 * x) * (-(24 * y)) = 168 * (x * y) := by
        have : -(24 * y) = (-24) * y := by omega
        rw [this, Int.mul_assoc, Int.mul_left_comm x (-24) y, ← Int.mul_assoc]; rfl
      have t3 : (-(24 * y)) * (-7 * x) = 168 * (x * y) := by
        have : -(24 * y) = (-24) * y := by omega
        rw [this, Int.mul_comm ((-24) * y) (-7 * x), Int.mul_assoc,
          Int.mul_left_comm x (-24) y, ← Int.mul_assoc]; rfl
      have t4 : (-(24 * y)) * (-(24 * y)) = 576 * (y * y) := by
        have : -(24 * y) = (-24) * y := by omega
        rw [this, Int.mul_assoc, Int.mul_left_comm y (-24) y, ← Int.mul_assoc]; rfl
      rw [t1, t2, t3, t4]
      omega
    have expand2 :
        (24 * x - 7 * y) * (24 * x - 7 * y) =
          576 * (x * x) - 336 * (x * y) + 49 * (y * y) := by
      simp only [Int.sub_eq_add_neg, Int.add_mul, Int.mul_add]
      have s1 : (24 * x) * (24 * x) = 576 * (x * x) := by
        rw [Int.mul_assoc, Int.mul_left_comm x 24 x, ← Int.mul_assoc]; rfl
      have s2 : (24 * x) * (-(7 * y)) = (-168) * (x * y) := by
        have : -(7 * y) = (-7) * y := by omega
        rw [this, Int.mul_assoc, Int.mul_left_comm x (-7) y, ← Int.mul_assoc]; rfl
      have s3 : (-(7 * y)) * (24 * x) = (-168) * (x * y) := by
        have : -(7 * y) = (-7) * y := by omega
        rw [this, Int.mul_comm ((-7) * y) (24 * x), Int.mul_assoc,
          Int.mul_left_comm x (-7) y, ← Int.mul_assoc]; rfl
      have s4 : (-(7 * y)) * (-(7 * y)) = 49 * (y * y) := by
        have : -(7 * y) = (-7) * y := by omega
        rw [this, Int.mul_assoc, Int.mul_left_comm y (-7) y, ← Int.mul_assoc]; rfl
      rw [s1, s2, s3, s4]
      omega
    rw [expand1, expand2]
    omega
  have hNormAll : ∀ n : Nat,
      (gaussianPythagoreanPow n).1 ^ 2 + (gaussianPythagoreanPow n).2 ^ 2 =
        ((25 : Int) ^ n) ^ 2 := by
    intro n
    induction n with
    | zero => decide
    | succ n ih =>
        simp only [gaussianPythagoreanPow]
        rw [hNormStep, ih]
        have hpow : (25 : Int) ^ (n + 1) = (25 : Int) ^ n * 25 := Int.pow_succ 25 n
        rw [hpow, hSq ((25 : Int) ^ n * 25), hSq ((25 : Int) ^ n)]
        let u := (25 : Int) ^ n
        change 625 * (u * u) = (u * 25) * (u * 25)
        rw [Int.mul_assoc u 25 (u * 25), Int.mul_left_comm 25 u 25,
          ← Int.mul_assoc u u (25 * 25), Int.mul_comm (u * u) (25 * 25)]
        rfl
  refine ⟨by decide, by decide, by decide, by decide, by decide, ?_, ?_, by decide, hNormAll, rfl, ?_⟩
  · intro n hn
    match n with
    | 0 => decide
    | 1 => decide
    | 2 => decide
    | 3 => decide
    | 4 => decide
    | 5 => decide
    | 6 => decide
    | 7 => decide
    | 8 => decide
    | 9 => decide
    | 10 => decide
    | 11 => decide
    | 12 => decide
    | n + 13 => omega
  · intro n hn
    match n with
    | 0 => decide
    | 1 => decide
    | 2 => decide
    | 3 => decide
    | 4 => decide
    | 5 => decide
    | 6 => decide
    | 7 => decide
    | 8 => decide
    | 9 => decide
    | 10 => decide
    | 11 => decide
    | 12 => decide
    | n + 13 => omega
  · intro L hL
    omega

/-! ## Challenge Theorem 6: All-`n` Closed Form & 69-Digit Sign Flip of Variant B (`B_0 = 1`) -/

private def stateWindow (f : Nat → Int) (n : Nat) : List Int :=
  [f n, f (n + 1), f (n + 2), f (n + 3), f (n + 4), f (n + 5)]

private theorem order6_unit_kick_step_eq (n : Nat) :
    order6UnitKickClosedForm (n + 6) =
      -244140625 * order6UnitKickClosedForm n +
      8593750 * order6UnitKickClosedForm (n + 1) +
      (-419375) * order6UnitKickClosedForm (n + 2) +
      37300 * order6UnitKickClosedForm (n + 3) +
      (-671) * order6UnitKickClosedForm (n + 4) +
      22 * order6UnitKickClosedForm (n + 5) := by
  unfold order6UnitKickClosedForm
  have hp1 : (25 : Int) ^ (n + 1) = (25 : Int) ^ n * 25 := Int.pow_succ 25 n
  have hp2 : (25 : Int) ^ (n + 2) = (25 : Int) ^ (n + 1) * 25 := Int.pow_succ 25 (n + 1)
  have hp3 : (25 : Int) ^ (n + 3) = (25 : Int) ^ (n + 2) * 25 := Int.pow_succ 25 (n + 2)
  have hp4 : (25 : Int) ^ (n + 4) = (25 : Int) ^ (n + 3) * 25 := Int.pow_succ 25 (n + 3)
  have hp5 : (25 : Int) ^ (n + 5) = (25 : Int) ^ (n + 4) * 25 := Int.pow_succ 25 (n + 4)
  have hp6 : (25 : Int) ^ (n + 6) = (25 : Int) ^ (n + 5) * 25 := Int.pow_succ 25 (n + 5)
  have hc1 : ((n + 1 : Nat) : Int) = (n : Int) + 1 := by omega
  have hc2 : ((n + 2 : Nat) : Int) = (n : Int) + 2 := by omega
  have hc3 : ((n + 3 : Nat) : Int) = (n : Int) + 3 := by omega
  have hc4 : ((n + 4 : Nat) : Int) = (n : Int) + 4 := by omega
  have hc5 : ((n + 5 : Nat) : Int) = (n : Int) + 5 := by omega
  have hc6 : ((n + 6 : Nat) : Int) = (n : Int) + 6 := by omega
  simp only [gaussianPythagoreanPow, hp1, hp2, hp3, hp4, hp5, hp6, hc1, hc2, hc3, hc4, hc5, hc6]
  grind

private theorem iterStep_stateWindow_unit_kick (n : Nat) :
    iterStep (recurrenceStep order6PythagoreanCoeffs) n order6UnitKickInit =
      stateWindow order6UnitKickClosedForm n := by
  have h0 : order6UnitKickInit = stateWindow order6UnitKickClosedForm 0 := by decide
  rw [h0]
  have hGen : ∀ (k m : Nat),
      iterStep (recurrenceStep order6PythagoreanCoeffs) k (stateWindow order6UnitKickClosedForm m) =
        stateWindow order6UnitKickClosedForm (m + k) := by
    intro k
    induction k with
    | zero => intro m; simp [iterStep]
    | succ k ih =>
        intro m
        rw [iterStep]
        have hStep : recurrenceStep order6PythagoreanCoeffs (stateWindow order6UnitKickClosedForm m) =
            stateWindow order6UnitKickClosedForm (m + 1) := by
          simp only [recurrenceStep, stateWindow, order6PythagoreanCoeffs, List.tail_cons,
            List.zipWith_cons_cons, List.zipWith_nil_right, listSumInt, List.cons_append, List.nil_append]
          have hRec := order6_unit_kick_step_eq m
          have hm1 : m + 1 + 1 = m + 2 := by omega
          have hm2 : m + 1 + 2 = m + 3 := by omega
          have hm3 : m + 1 + 3 = m + 4 := by omega
          have hm4 : m + 1 + 4 = m + 5 := by omega
          have hm5 : m + 1 + 5 = m + 6 := by omega
          rw [hm1, hm2, hm3, hm4, hm5]
          congr 1; congr 1; congr 1; congr 1; congr 1; congr 1
          omega
        rw [hStep, ih (m + 1)]
        have hAssoc : m + 1 + k = m + (k + 1) := by omega
        rw [hAssoc]
  have hFinal := hGen n 0
  rw [Nat.zero_add] at hFinal
  exact hFinal

private theorem order6_unit_kick_listRecurrence_eq_closedForm (n : Nat) :
    listRecurrence order6PythagoreanCoeffs order6UnitKickInit n =
      order6UnitKickClosedForm n := by
  unfold listRecurrence
  rw [iterStep_stateWindow_unit_kick]
  rfl

-- 2. Dyadic Complex-Ball Soundness & 69-Digit Sign Certificate
private def dyadicScale : Int := Int.ofNat (Nat.shiftLeft 1 1024)
private def intAbsVal (x : Int) : Int := if 0 ≤ x then x else -x
private abbrev ComplexBall := Int × Int × Int

private def cballMul : ComplexBall → ComplexBall → ComplexBall
  | (x1, y1, r1), (x2, y2, r2) =>
    let S := dyadicScale
    ((x1 * x2 - y1 * y2) / S, (x1 * y2 + y1 * x2) / S,
     2 * r1 + ((intAbsVal x1 + intAbsVal y1) * r2) / S + 2)

private def wBaseBall : ComplexBall := ((-7 * dyadicScale) / 25, (24 * dyadicScale) / 25, 1)

private def bitsStep (acc : Nat) : List Bool → Nat
  | [] => acc
  | false :: bs => bitsStep (2 * acc) bs
  | true :: bs => bitsStep (2 * acc + 1) bs

private def ballStep (acc : ComplexBall) : List Bool → ComplexBall
  | [] => acc
  | false :: bs => ballStep (cballMul acc acc) bs
  | true :: bs => ballStep (cballMul (cballMul acc acc) wBaseBall) bs

private def BallValid (e : Nat) (b : ComplexBall) : Prop :=
  let D := (25 : Int) ^ e
  let g := gaussianPythagoreanPow e
  0 ≤ b.2.2 ∧
  intAbsVal (dyadicScale * g.1 - b.1 * D) ≤ b.2.2 * D ∧
  intAbsVal (dyadicScale * g.2 - b.2.1 * D) ≤ b.2.2 * D

private theorem gaussian_norm_sq : ∀ e : Nat,
    (gaussianPythagoreanPow e).1 ^ 2 + (gaussianPythagoreanPow e).2 ^ 2 = ((25 : Int) ^ e) ^ 2
  | 0 => by decide
  | e + 1 => by
      have ih := gaussian_norm_sq e
      have hp : (25 : Int) ^ (e + 1) = (25 : Int) ^ e * 25 := Int.pow_succ 25 e
      simp only [gaussianPythagoreanPow, hp]
      grind

private theorem pow25_pos : ∀ e : Nat, 0 < (25 : Int) ^ e
  | 0 => by decide
  | e + 1 => by
      rw [Int.pow_succ]
      have ih := pow25_pos e
      omega

private theorem pow25_add (e1 : Nat) : ∀ e2 : Nat, (25 : Int) ^ (e1 + e2) = (25 : Int) ^ e1 * (25 : Int) ^ e2
  | 0 => by
      have h0 : (25 : Int) ^ 0 = 1 := rfl
      rw [Nat.add_zero, h0, Int.mul_one]
  | e2 + 1 => by
      have h1 : e1 + (e2 + 1) = (e1 + e2) + 1 := by omega
      rw [h1, Int.pow_succ, Int.pow_succ, pow25_add e1 e2]
      grind

private theorem gaussian_pow_add (e1 : Nat) : ∀ e2 : Nat,
    gaussianPythagoreanPow (e1 + e2) =
      let g1 := gaussianPythagoreanPow e1
      let g2 := gaussianPythagoreanPow e2
      (g1.1 * g2.1 - g1.2 * g2.2, g1.1 * g2.2 + g1.2 * g2.1)
  | 0 => by
      ext <;> dsimp [gaussianPythagoreanPow] <;> grind
  | e2 + 1 => by
      have h1 : e1 + (e2 + 1) = (e1 + e2) + 1 := by omega
      rw [h1]
      simp only [gaussianPythagoreanPow]
      rw [gaussian_pow_add e1 e2]
      ext <;> dsimp only <;> grind

private theorem int_abs_nonneg (x : Int) : 0 ≤ intAbsVal x := by
  unfold intAbsVal; split <;> omega

private theorem int_abs_add_le (x y : Int) : intAbsVal (x + y) ≤ intAbsVal x + intAbsVal y := by
  unfold intAbsVal; repeat split <;> omega

private theorem int_abs_sub_le (x y : Int) : intAbsVal (x - y) ≤ intAbsVal x + intAbsVal y := by
  unfold intAbsVal; repeat split <;> omega

private theorem int_abs_mul (x y : Int) : intAbsVal (x * y) = intAbsVal x * intAbsVal y := by
  unfold intAbsVal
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

private theorem int_mul_le_mul_nonneg {a b c d : Int} (ha : 0 ≤ a) (hc : 0 ≤ c) (hab : a ≤ b) (hcd : c ≤ d) :
    a * c ≤ b * d :=
  Int.le_trans (Int.mul_le_mul_of_nonneg_left hcd ha)
    (Int.mul_le_mul_of_nonneg_right hab (Int.le_trans hc hcd))

private theorem int_sq_nonneg (x : Int) : 0 ≤ x ^ 2 := by
  have h : x ^ 2 = x * x := by grind
  rw [h]
  by_cases hx : 0 ≤ x
  · exact Int.mul_nonneg hx hx
  · have hnx : 0 ≤ -x := by omega
    have hp : 0 ≤ (-x) * (-x) := Int.mul_nonneg hnx hnx
    have heq : (-x) * (-x) = x * x := by grind
    omega

private theorem gaussian_comp_le_pow25 (e : Nat) :
    intAbsVal (gaussianPythagoreanPow e).1 ≤ (25 : Int) ^ e ∧
    intAbsVal (gaussianPythagoreanPow e).2 ≤ (25 : Int) ^ e := by
  let A := (gaussianPythagoreanPow e).1
  let C := (gaussianPythagoreanPow e).2
  let D := (25 : Int) ^ e
  have hD : 0 ≤ D := Int.le_of_lt (pow25_pos e)
  have hNorm : A ^ 2 + C ^ 2 = D ^ 2 := gaussian_norm_sq e
  have hAbsSq : ∀ x : Int, (intAbsVal x) * (intAbsVal x) = x ^ 2 := by
    intro x; unfold intAbsVal; split <;> grind
  have hBound : ∀ u : Int, 0 ≤ u → u * u ≤ D ^ 2 → u ≤ D := by
    intro u hu hsq
    by_cases hle : u ≤ D
    · exact hle
    · have hgt : D + 1 ≤ u := by omega
      have hmul : (D + 1) * (D + 1) ≤ u * u :=
        int_mul_le_mul_nonneg (by omega) (by omega) hgt hgt
      have hD2 : (D + 1) * (D + 1) = D ^ 2 + 2 * D + 1 := by grind
      omega
  constructor
  · apply hBound (intAbsVal A) (int_abs_nonneg A)
    rw [hAbsSq A]
    have hC2 : 0 ≤ C ^ 2 := int_sq_nonneg C
    omega
  · apply hBound (intAbsVal C) (int_abs_nonneg C)
    rw [hAbsSq C]
    have hA2 : 0 ≤ A ^ 2 := int_sq_nonneg A
    omega

private theorem dyadicScale_pos : 0 < dyadicScale := by decide

private theorem cballMul_valid {e1 e2 : Nat} {b1 b2 : ComplexBall}
    (hv1 : BallValid e1 b1) (hv2 : BallValid e2 b2) :
    BallValid (e1 + e2) (cballMul b1 b2) := by
  rcases b1 with ⟨x1, y1, r1⟩
  rcases b2 with ⟨x2, y2, r2⟩
  unfold BallValid at hv1 hv2
  dsimp only at hv1 hv2
  rcases hv1 with ⟨hr1, hx1, hy1⟩
  rcases hv2 with ⟨hr2, hx2, hy2⟩
  unfold BallValid cballMul
  dsimp only
  have hSpos : 0 < dyadicScale := dyadicScale_pos
  have hSne : dyadicScale ≠ 0 := by omega
  have hD1 : 0 ≤ (25 : Int) ^ e1 := Int.le_of_lt (pow25_pos e1)
  have hD2 : 0 ≤ (25 : Int) ^ e2 := Int.le_of_lt (pow25_pos e2)
  have hD12 : (25 : Int) ^ (e1 + e2) = (25 : Int) ^ e1 * (25 : Int) ^ e2 := pow25_add e1 e2
  have hG12 := gaussian_pow_add e1 e2
  obtain ⟨hA2le, hC2le⟩ := gaussian_comp_le_pow25 e2
  rw [hD12, hG12]
  dsimp only
  generalize dyadicScale = S at hSpos hSne hx1 hy1 hx2 hy2 ⊢
  generalize (25 : Int) ^ e1 = D1 at hD1 hx1 hy1 ⊢
  generalize (25 : Int) ^ e2 = D2 at hD2 hx2 hy2 hA2le hC2le ⊢
  generalize (gaussianPythagoreanPow e1).1 = A1 at hx1 ⊢
  generalize (gaussianPythagoreanPow e1).2 = C1 at hy1 ⊢
  generalize (gaussianPythagoreanPow e2).1 = A2 at hx2 hA2le ⊢
  generalize (gaussianPythagoreanPow e2).2 = C2 at hy2 hC2le ⊢
  have hKnonneg : 0 ≤ (intAbsVal x1 + intAbsVal y1) * r2 :=
    Int.mul_nonneg (by have := int_abs_nonneg x1; have := int_abs_nonneg y1; omega) hr2
  have hKdivNonneg : 0 ≤ ((intAbsVal x1 + intAbsVal y1) * r2) / S :=
    Int.ediv_nonneg hKnonneg (Int.le_of_lt hSpos)
  have hNrNonneg : 0 ≤ 2 * r1 + ((intAbsVal x1 + intAbsVal y1) * r2) / S + 2 := by omega
  have hKbound : (intAbsVal x1 + intAbsVal y1) * r2 ≤ S * (((intAbsVal x1 + intAbsVal y1) * r2) / S + 1) := by
    have hdm := Int.mul_ediv_add_emod ((intAbsVal x1 + intAbsVal y1) * r2) S
    have hmlt := Int.emod_lt_of_pos ((intAbsVal x1 + intAbsVal y1) * r2) hSpos
    grind
  have hRemBound : ∀ raw : Int, intAbsVal (raw - S * (raw / S)) ≤ S := by
    intro raw
    have hdm := Int.mul_ediv_add_emod raw S
    have hm0 := Int.emod_nonneg raw hSne
    have hmlt := Int.emod_lt_of_pos raw hSpos
    have hrem : raw - S * (raw / S) = raw % S := by omega
    rw [hrem]
    unfold intAbsVal; split <;> omega
  have hCancelS : ∀ u B : Int, intAbsVal (S * u) ≤ S * B → intAbsVal u ≤ B := by
    intro u B h
    rw [int_abs_mul] at h
    have hSAbs : intAbsVal S = S := by unfold intAbsVal; split <;> omega
    rw [hSAbs] at h
    by_cases hle : intAbsVal u ≤ B
    · exact hle
    · have hgt : B + 1 ≤ intAbsVal u := by omega
      have hmul : S * (B + 1) ≤ S * intAbsVal u := Int.mul_le_mul_of_nonneg_left hgt (Int.le_of_lt hSpos)
      have hDist : S * (B + 1) = S * B + S := by grind
      omega
  refine ⟨hNrNonneg, ?_, ?_⟩
  · apply hCancelS
    have hId : S * (S * (A1 * A2 - C1 * C2) - ((x1 * x2 - y1 * y2) / S) * (D1 * D2)) =
        (((S * A1 - x1 * D1) * (S * A2) + (x1 * D1) * (S * A2 - x2 * D2)) -
         ((S * C1 - y1 * D1) * (S * C2) + (y1 * D1) * (S * C2 - y2 * D2))) +
        ((x1 * x2 - y1 * y2) - S * ((x1 * x2 - y1 * y2) / S)) * (D1 * D2) := by grind
    rw [hId]
    have ht1 : intAbsVal ((S * A1 - x1 * D1) * (S * A2)) ≤ (r1 * D1) * (S * D2) := by
      rw [int_abs_mul, int_abs_mul]
      have hSAbs : intAbsVal S = S := by unfold intAbsVal; split <;> omega
      rw [hSAbs]
      exact int_mul_le_mul_nonneg (int_abs_nonneg _) (Int.mul_nonneg (Int.le_of_lt hSpos) (int_abs_nonneg _))
        hx1 (Int.mul_le_mul_of_nonneg_left hA2le (Int.le_of_lt hSpos))
    have ht2 : intAbsVal ((x1 * D1) * (S * A2 - x2 * D2)) ≤ (intAbsVal x1 * D1) * (r2 * D2) := by
      rw [int_abs_mul, int_abs_mul]
      have hD1Abs : intAbsVal D1 = D1 := by unfold intAbsVal; split <;> omega
      rw [hD1Abs]
      exact Int.mul_le_mul_of_nonneg_left hx2 (Int.mul_nonneg (int_abs_nonneg _) hD1)
    have ht3 : intAbsVal ((S * C1 - y1 * D1) * (S * C2)) ≤ (r1 * D1) * (S * D2) := by
      rw [int_abs_mul, int_abs_mul]
      have hSAbs : intAbsVal S = S := by unfold intAbsVal; split <;> omega
      rw [hSAbs]
      exact int_mul_le_mul_nonneg (int_abs_nonneg _) (Int.mul_nonneg (Int.le_of_lt hSpos) (int_abs_nonneg _))
        hy1 (Int.mul_le_mul_of_nonneg_left hC2le (Int.le_of_lt hSpos))
    have ht4 : intAbsVal ((y1 * D1) * (S * C2 - y2 * D2)) ≤ (intAbsVal y1 * D1) * (r2 * D2) := by
      rw [int_abs_mul, int_abs_mul]
      have hD1Abs : intAbsVal D1 = D1 := by unfold intAbsVal; split <;> omega
      rw [hD1Abs]
      exact Int.mul_le_mul_of_nonneg_left hy2 (Int.mul_nonneg (int_abs_nonneg _) hD1)
    have ht5 : intAbsVal (((x1 * x2 - y1 * y2) - S * ((x1 * x2 - y1 * y2) / S)) * (D1 * D2)) ≤ S * (D1 * D2) := by
      rw [int_abs_mul]
      have hD12Abs : intAbsVal (D1 * D2) = D1 * D2 := by
        have hp : 0 ≤ D1 * D2 := Int.mul_nonneg hD1 hD2
        unfold intAbsVal; split <;> omega
      rw [hD12Abs]
      exact Int.mul_le_mul_of_nonneg_right (hRemBound _) (Int.mul_nonneg hD1 hD2)
    have hTri1 := int_abs_add_le
      (((S * A1 - x1 * D1) * (S * A2) + (x1 * D1) * (S * A2 - x2 * D2)) -
       ((S * C1 - y1 * D1) * (S * C2) + (y1 * D1) * (S * C2 - y2 * D2)))
      (((x1 * x2 - y1 * y2) - S * ((x1 * x2 - y1 * y2) / S)) * (D1 * D2))
    have hTri2 := int_abs_sub_le
      ((S * A1 - x1 * D1) * (S * A2) + (x1 * D1) * (S * A2 - x2 * D2))
      ((S * C1 - y1 * D1) * (S * C2) + (y1 * D1) * (S * C2 - y2 * D2))
    have hTri3 := int_abs_add_le ((S * A1 - x1 * D1) * (S * A2)) ((x1 * D1) * (S * A2 - x2 * D2))
    have hTri4 := int_abs_add_le ((S * C1 - y1 * D1) * (S * C2)) ((y1 * D1) * (S * C2 - y2 * D2))
    have hKmul : (r1 * D1) * (S * D2) + (intAbsVal x1 * D1) * (r2 * D2) +
        ((r1 * D1) * (S * D2) + (intAbsVal y1 * D1) * (r2 * D2)) + S * (D1 * D2) ≤
        S * ((2 * r1 + ((intAbsVal x1 + intAbsVal y1) * r2) / S + 2) * (D1 * D2)) := by
      have hEq : (r1 * D1) * (S * D2) + (intAbsVal x1 * D1) * (r2 * D2) +
          ((r1 * D1) * (S * D2) + (intAbsVal y1 * D1) * (r2 * D2)) + S * (D1 * D2) =
          (2 * S * r1 + ((intAbsVal x1 + intAbsVal y1) * r2) + S) * (D1 * D2) := by grind
      have hBr : 2 * S * r1 + ((intAbsVal x1 + intAbsVal y1) * r2) + S ≤
          S * (2 * r1 + ((intAbsVal x1 + intAbsVal y1) * r2) / S + 2) := by grind
      have hRhs : S * (2 * r1 + ((intAbsVal x1 + intAbsVal y1) * r2) / S + 2) * (D1 * D2) =
          S * ((2 * r1 + ((intAbsVal x1 + intAbsVal y1) * r2) / S + 2) * (D1 * D2)) := by grind
      rw [hEq, ← hRhs]
      exact Int.mul_le_mul_of_nonneg_right hBr (Int.mul_nonneg hD1 hD2)
    omega
  · apply hCancelS
    have hId : S * (S * (A1 * C2 + C1 * A2) - ((x1 * y2 + y1 * x2) / S) * (D1 * D2)) =
        (((S * A1 - x1 * D1) * (S * C2) + (x1 * D1) * (S * C2 - y2 * D2)) +
         ((S * C1 - y1 * D1) * (S * A2) + (y1 * D1) * (S * A2 - x2 * D2))) +
        ((x1 * y2 + y1 * x2) - S * ((x1 * y2 + y1 * x2) / S)) * (D1 * D2) := by grind
    rw [hId]
    have ht1 : intAbsVal ((S * A1 - x1 * D1) * (S * C2)) ≤ (r1 * D1) * (S * D2) := by
      rw [int_abs_mul, int_abs_mul]
      have hSAbs : intAbsVal S = S := by unfold intAbsVal; split <;> omega
      rw [hSAbs]
      exact int_mul_le_mul_nonneg (int_abs_nonneg _) (Int.mul_nonneg (Int.le_of_lt hSpos) (int_abs_nonneg _))
        hx1 (Int.mul_le_mul_of_nonneg_left hC2le (Int.le_of_lt hSpos))
    have ht2 : intAbsVal ((x1 * D1) * (S * C2 - y2 * D2)) ≤ (intAbsVal x1 * D1) * (r2 * D2) := by
      rw [int_abs_mul, int_abs_mul]
      have hD1Abs : intAbsVal D1 = D1 := by unfold intAbsVal; split <;> omega
      rw [hD1Abs]
      exact Int.mul_le_mul_of_nonneg_left hy2 (Int.mul_nonneg (int_abs_nonneg _) hD1)
    have ht3 : intAbsVal ((S * C1 - y1 * D1) * (S * A2)) ≤ (r1 * D1) * (S * D2) := by
      rw [int_abs_mul, int_abs_mul]
      have hSAbs : intAbsVal S = S := by unfold intAbsVal; split <;> omega
      rw [hSAbs]
      exact int_mul_le_mul_nonneg (int_abs_nonneg _) (Int.mul_nonneg (Int.le_of_lt hSpos) (int_abs_nonneg _))
        hy1 (Int.mul_le_mul_of_nonneg_left hA2le (Int.le_of_lt hSpos))
    have ht4 : intAbsVal ((y1 * D1) * (S * A2 - x2 * D2)) ≤ (intAbsVal y1 * D1) * (r2 * D2) := by
      rw [int_abs_mul, int_abs_mul]
      have hD1Abs : intAbsVal D1 = D1 := by unfold intAbsVal; split <;> omega
      rw [hD1Abs]
      exact Int.mul_le_mul_of_nonneg_left hx2 (Int.mul_nonneg (int_abs_nonneg _) hD1)
    have ht5 : intAbsVal (((x1 * y2 + y1 * x2) - S * ((x1 * y2 + y1 * x2) / S)) * (D1 * D2)) ≤ S * (D1 * D2) := by
      rw [int_abs_mul]
      have hD12Abs : intAbsVal (D1 * D2) = D1 * D2 := by
        have hp : 0 ≤ D1 * D2 := Int.mul_nonneg hD1 hD2
        unfold intAbsVal; split <;> omega
      rw [hD12Abs]
      exact Int.mul_le_mul_of_nonneg_right (hRemBound _) (Int.mul_nonneg hD1 hD2)
    have hTri1 := int_abs_add_le
      (((S * A1 - x1 * D1) * (S * C2) + (x1 * D1) * (S * C2 - y2 * D2)) +
       ((S * C1 - y1 * D1) * (S * A2) + (y1 * D1) * (S * A2 - x2 * D2)))
      (((x1 * y2 + y1 * x2) - S * ((x1 * y2 + y1 * x2) / S)) * (D1 * D2))
    have hTri2 := int_abs_add_le
      ((S * A1 - x1 * D1) * (S * C2) + (x1 * D1) * (S * C2 - y2 * D2))
      ((S * C1 - y1 * D1) * (S * A2) + (y1 * D1) * (S * A2 - x2 * D2))
    have hTri3 := int_abs_add_le ((S * A1 - x1 * D1) * (S * C2)) ((x1 * D1) * (S * C2 - y2 * D2))
    have hTri4 := int_abs_add_le ((S * C1 - y1 * D1) * (S * A2)) ((y1 * D1) * (S * A2 - x2 * D2))
    have hKmul : (r1 * D1) * (S * D2) + (intAbsVal x1 * D1) * (r2 * D2) +
        ((r1 * D1) * (S * D2) + (intAbsVal y1 * D1) * (r2 * D2)) + S * (D1 * D2) ≤
        S * ((2 * r1 + ((intAbsVal x1 + intAbsVal y1) * r2) / S + 2) * (D1 * D2)) := by
      have hEq : (r1 * D1) * (S * D2) + (intAbsVal x1 * D1) * (r2 * D2) +
          ((r1 * D1) * (S * D2) + (intAbsVal y1 * D1) * (r2 * D2)) + S * (D1 * D2) =
          (2 * S * r1 + ((intAbsVal x1 + intAbsVal y1) * r2) + S) * (D1 * D2) := by grind
      have hBr : 2 * S * r1 + ((intAbsVal x1 + intAbsVal y1) * r2) + S ≤
          S * (2 * r1 + ((intAbsVal x1 + intAbsVal y1) * r2) / S + 2) := by grind
      have hRhs : S * (2 * r1 + ((intAbsVal x1 + intAbsVal y1) * r2) / S + 2) * (D1 * D2) =
          S * ((2 * r1 + ((intAbsVal x1 + intAbsVal y1) * r2) / S + 2) * (D1 * D2)) := by grind
      rw [hEq, ← hRhs]
      exact Int.mul_le_mul_of_nonneg_right hBr (Int.mul_nonneg hD1 hD2)
    omega

private theorem wBaseBall_valid : BallValid 1 wBaseBall := by unfold BallValid; decide

private theorem ballStep_valid : ∀ (bs : List Bool) (e : Nat) (b : ComplexBall),
    BallValid e b → BallValid (bitsStep e bs) (ballStep b bs)
  | [], e, b, hv => hv
  | false :: bs, e, b, hv => by
      simp only [bitsStep, ballStep]
      have h2 : 2 * e = e + e := Nat.two_mul e
      rw [h2]
      exact ballStep_valid bs (e + e) (cballMul b b) (cballMul_valid hv hv)
  | true :: bs, e, b, hv => by
      simp only [bitsStep, ballStep]
      have h2 : 2 * e + 1 = (e + e) + 1 := by omega
      rw [h2]
      exact ballStep_valid bs ((e + e) + 1) (cballMul (cballMul b b) wBaseBall)
        (cballMul_valid (cballMul_valid hv hv) wBaseBall_valid)

private def bState1 : ComplexBall := (-98205462660987357641866959616733971767264102599006376217694362078048981165559952092140964291034800974254099100141921128598174296679069419076424410713258962164598927026922525914442343025405718855595919567836604817498614594208386013284707690678430284705758529479466573616239134989311366629257266959263146920364, 150574543581750315717775777228051797597988475994394630977460981731847118668859467032443394434962970397006865275103758360696650863761579119586864356684033195287150719464386608137725136582299642527200114011485520613310591659327142683494588849139236747114588843575724328150246563672684474314710426681352559729172, 2793485)
private theorem hStep0 : bitsStep 0 [true, false, false, false, true, false, false, true, true, false] = 550 ∧ ballStep (dyadicScale, (0 : Int), (0 : Int)) [true, false, false, false, true, false, false, true, true, false] = bState1 := by decide
private def bState2 : ComplexBall := (-106940508454789772388431324962939773764497265011452751601629348007184710059356073425069627429888732192093435454312630549328789988022819989702792947843516866864539368336559545476234281735580700673698629234144497324944302994398745667872660655360555664246631422947242043101747810670346878943706786905055183836206, -144501673771420531975242473619260323572701295786455853627641966101213399014100830405852628177604627560197105782171662687313958936561041451481286858761048393405662521706219092032947250421828215818356497747030571596645514820636801454831567071594351762629645969382002099831167447374129236163626474787394252289074, 3548502841908)
private theorem hStep1 : bitsStep 550 [true, false, false, true, true, false, false, false, false, false] = 563808 ∧ ballStep bState1 [true, false, false, true, true, false, false, false, false, false] = bState2 := by decide
private def bState3 : ComplexBall := (112486586652089828173918477905085788776280284164127699125955900673717985105939641691339765089685587494877200473522703021432054092144686686430341589301868760442608893470450412250486539883686957259353819141954537341436087120994158251871214772334030224201051807488915473433049155531763552286756551814419979391830, -140227578937500357181400527797059984300683842721107553676005751697772742669956247109159589910104219378661283914720702853941999728825989846440933889796485983430002314910585252745613508916444811752337178356928002035660468323008646766422166264734811202670271297818885326909103070007066199742357209629114782716584, 19533926209422011034)
private theorem hStep2 : bitsStep 563808 [true, false, false, true, false, true, true, false, true, false] = 577339994 ∧ ballStep bState2 [true, false, false, true, false, true, true, false, true, false] = bState3 := by decide
private def bState4 : ComplexBall := (151466349255299902084559810507755683568149092167934656146126274986036986229948330652293339292794345007371875051817754181335935921818902855667329282672246853058111886935217485577996857791641616373224428689826174567544777250430493541459881106699590521729291906988828886927104830969480338402319559820611041685923, 96824331211645960420481999418579577366190799908403555718139970794862540813743962549139280096721880073860294366669725782761657581574656262379089747593553542020209761723136027020408331881845340696503301313476970046977739655349154533387566202638080696202041776303112207257017310845860538502951903382990252467880, 165992839055483492779999840)
private theorem hStep3 : bitsStep 577339994 [false, true, true, true, false, true, true, false, true, false] = 591196154330 ∧ ballStep bState3 [false, true, true, true, false, true, true, false, true, false] = bState4 := by decide
private def bState5 : ComplexBall := (13376804050420405779937682346892577505593479246482588881925858036338859797117826765847354559630559019901998199964141482800718677435974441008014270717310868563103033351436191358222782529868414718766938863761153390014463576257309049781306155312122213041114444449945584183431910967421258965532170492207115279459, -179270932347404450951494522856638384048441550274998439953193382127008583050961886893085152885528067560277049825062738834786422313987795906306971275064026265017486515561140455663314499921016471925639523843515373881394209077013587110023241884404470347294034459006168733018738254978706918355264803083256765470819, 9670690470669939161092381270949177)
private theorem hStep4 : bitsStep 591196154330 [true, true, true, false, true, true, true, true, true, true] = 605384862034879 ∧ ballStep bState4 [true, true, true, false, true, true, true, true, true, true] = bState5 := by decide
private def bState6 : ComplexBall := (164114841082472368056781436510160258106252048544484808510928101097450869861125334013624963042928441122658080827066420305883645762794567578075535922786277853149938853339795945386262532464283669111723385753495443371867101120261571533707661175048772879241220329616711542871210730957746666430618641222163334546099, -73371145607696811761309172166276019097932444786352457627611102892144447559762216228069629595960946204711119780665177537764515640364449486038316365987243818073483736703853125494624625961800232447367512911451057203538903421565748387669381470234992182503686644162637784789328998290354714265814250359449809799815, 145872272692657144420432487660115554172265)
private theorem hStep5 : bitsStep 605384862034879 [false, true, true, true, false, true, true, true, false, true] = 619914098723716573 ∧ ballStep bState5 [false, true, true, true, false, true, true, true, false, true] = bState6 := by decide
private def bState7 : ComplexBall := (-132323358446117167371571664306772427314906318244334879720538444295661098825841202512220561251309380539431940134138902228543810614674119226198163553787645210441008389835384412241675625387419767917680679406942573950532251944944798604283312853296388366142918722169646415474405035664926470588528787332072825573398, 121686214834924501424979142944834030419672514908156648180073479514934871353244560269089592832402539471098447468895134343653526689013236128899782306125682042851631424501770300937850154282679562688899396163043162122325953123220059904014121951479497352493207163559250092129289144007388952895620247609629724733277, 189834457985831902298951658748213219204147635805)
private theorem hStep6 : bitsStep 619914098723716573 [false, true, false, true, true, false, false, false, false, false] = 634792037093085771104 ∧ ballStep bState6 [false, true, false, true, true, false, false, false, false, false] = bState7 := by decide
private def bState8 : ComplexBall := (6968595197528729955586324336698007516194169722617708403017018332933705495285120287258681729649373745763276100273373247410271522495376431318674674614511655565779851344875034202682540167038775167251074253226936542377069983037865345477745199182635265919644285021815065066909739335848234799216731241546555968618, -179634197056918944611108243246909199666011008597079682027444990810206282124823007331478571670607876347782464019082663166981558394355449628729152326213848271495414657805091024953318257598739340076968052197197218930626322349402706686699976263169663424935218652022095643128583093547409831602752789868651345818671, 884086439643743013730652254003158422606221953155203277)
private theorem hStep7 : bitsStep 634792037093085771104 [true, true, false, false, false, false, true, false, true, true] = 650027045983319829611275 ∧ ballStep bState7 [true, true, false, false, false, false, true, false, true, true] = bState8 := by decide
private def bState9 : ComplexBall := (-102938526657581769197200331824268064112247911236309939714288425702223562755956017995310737992612084226838401903471205587635275153542472246246420538136251601608080042294142333464990137191247697403059594828565832066230553486759480623155011015626758557818470134663098085825584654009914601870226182591055715350439, -147379326232946711680486692061531135902100813459847777952344785840689107525158265857075858185483497140692679034308814572959554856075733167428643366085106303792812195801149392424659078159168648177653826883861960663163095202034442679914676182965208548425535357460144503885446392861469516519982693848401101648074, 853850711272029617410816326725727803152043418562107985832534)
private theorem hStep8 : bitsStep 650027045983319829611275 [false, true, false, false, false, false, false, true, true, false] = 665627695086919505521945862 ∧ ballStep bState8 [false, true, false, false, false, false, false, true, true, false] = bState9 := by decide
private def bState10 : ComplexBall := (-62305640810367292835433403450917552708073258376904782000651958190245849374656614134057543417740362400230957589438047667328983083813508789605445965578931667659487684449484990099917668928205645996990693207709528013491004906396660198111066715536963432871791719781570791114575615802996345668281437755269903837942, 168626846007747239172111188978994869483998093525101945361949945064457383217883428693701324449388251870566244208787883175834831431342367457161151518079113735306264343467166768446507543503813144959469735020413388196462289974993513654401227573906360870492741430064713027904914840662370925734879464152250253650775, 32522814849296062208190680383412332631794735472536420675058707383127)
private theorem hStep9 : bitsStep 665627695086919505521945862 [true, false, true, true, true, false, true, true, true, true] = 681602759769005573654472563439 ∧ ballStep bState9 [true, false, true, true, true, false, true, true, true, true] = bState10 := by decide
private def bState11 : ComplexBall := (-78759130353187544514496153080326492346307900242274884455597804672801919238873420276111118744830779557945865086820304240637861682452419069968932813161317557668639696214410582373780949171158064578901151828133013330714994963135714615652227843072900621286218428874319343661930025351062615827684038276990981676321, -161598284202898081730898283265513516486104715491067928390357564189819624305195645241992470050766948120752799462972083568996006559271755558821320971246039357257372732919652144042868429745379235615776212005093116594782691969245476093691123483865893938899551351267441068397175104304790821749058909926460307898174, 338622053399196579011815215332405363662116758030539235169246181375986639261)
private theorem hStep10 : bitsStep 681602759769005573654472563439 [true, false, true, true, false, true, false, true, false, true] = 697961226003461707422179904962261 ∧ ballStep bState10 [true, false, true, true, false, true, false, true, false, true] = bState11 := by decide
private def bState12 : ComplexBall := (-169796561936258486529804759505672972136660927227630823808480605313091543956741167612004902397428634044009189868354819831640975664711044190029666082089018603012338399606221998583141301298607008380392427599216742671923488005416738581733174898198454072681475193141325386458874600940905231579607420606110186579460, 59043489276442182372245130736337869890013627873995178355894749922987081737158811853673137768837309078511678189280306033815609791615703086491327457160564393574505656975228614748245185864936078419224277210711947192821553740892991670534896527673219008230815928955881894643876475548780515588414161821431611242517, 1664168398890265345749602286394897214003366478138882639570596287771096921612799123)
private theorem hStep11 : bitsStep 697961226003461707422179904962261 [true, true, true, false, false, false, false, false, true, true] = 714712295427544788400312222681356163 ∧ ballStep bState11 [true, true, true, false, false, false, false, false, true, true] = bState12 := by decide
private def bState13 : ComplexBall := (-178494448507989880922514909336738065234214625188657985425638839979834192333069642641150216636402296010688792458528959656319213822700975942521765866963699991689274906265680048749575862745259176760318637200917995023459580393740820380726215186007959586683237296234030703886121646169807909243496448764286695285485, -21371427728150411826923777659258830858238436782905788609174021095239167782809623120461236221139809753426297064472116137585757733795331463698172985896066135067292749679863344618092066536518538445535249341917118686940331231947655881008955134727973220932274661880304960041357892908745990556535954441833807175498, 2034128957838945700179297179653304640114340350443091930361911756264374421421020120437187)
private theorem hStep12 : bitsStep 714712295427544788400312222681356163 [false, false, false, true, true, true, false, false, false, false] = 731865390517805863321919716025708711024 ∧ ballStep bState12 [false, false, false, true, true, true, false, false, false, false] = bState13 := by decide
private def bState14 : ComplexBall := (178453809153530942603680295575637529866815947778961856415451213266868960771469077896740391396531264160656903199133208781440120822806255879297862828962407777819266397369740803676034319167387360682496477301450038717195975447547060217010122572864120964540402049565207194632430121439923932983052805924735637164670, 21708156759756533119139285880497139029083240529241345609009048585221428024619976279285151899389998813581632723836437562002732649771027894286195049272314995440625104370539719313405718319850321889528823138256097733415132542033559937054594389064509121053423533652584225663421888127691930705532379947621339312875, 1733347119511914305336044878993286023969838376661459785035930056678031120166159686353079921794)
private theorem hStep13 : bitsStep 731865390517805863321919716025708711024 [false, true, false, false, true, false, false, false, true, false] = 749430159890233204041645789210325720088866 ∧ ballStep bState13 [false, true, false, false, true, false, false, false, true, false] = bState14 := by decide
private def bState15 : ComplexBall := (125731401805467219314747506118041199405262375933483999306750241376238890906639320049526353303297034501833031548951513425126947355223861908663871391570355907649721177593384823154833913915099606018768998039121376007991444952884191806068194684189455946160339063018471652736887327674541779322427024648726022207974, 128485877322541413091921162384836580204286022188569370774208819518649512047584364458873163648685040421370576073931017541664239076698808799549046946840816753106834107465853695727987227896006384406874325203622169485501172529518056972608185105736156418636195255916805451624432489656247856791055407072931690049013, 14731355631973518081580651992207165869965632926241516588547951407324193209809588125974793796542710927)
private theorem hStep14 : bitsStep 749430159890233204041645789210325720088866 [true, true, false, false, true, true, true, true, false, false] = 767416483727598800938645288151373537370999612 ∧ ballStep bState14 [true, true, false, false, true, true, true, true, false, false] = bState15 := by decide
private def bState16 : ComplexBall := (175646845498300699966207927444701289229918315860696230082565053304919199691661222355096995902582283681084430843218020109934851695932762831961203134474953752850731275805039541603595389322233337372982873809766723664363017692993387915333370503624144556774936959257905037842214577144252918853170263080684016899235, 38277823054702189159332565278495471263532245928304902606073761172861712525751535800170176531495032455056279274140366684063582814241403422115684154000100916495548538119360164387719938952462496893417089490033888673134702321337014085753772195095319871978882778368084605348963526258560228556020574036757893146671, 14890471137785662886241948211058478085532161917524271302176782038991780709022898850728247085048573272723750)
private theorem hStep15 : bitsStep 767416483727598800938645288151373537370999612 [true, false, true, false, false, false, true, false, false, false] = 785834479337061172161172775067006502267903603336 ∧ ballStep bState15 [true, false, true, false, false, false, true, false, false, false] = bState16 := by decide
private def bState17 : ComplexBall := (72081005359053138948038936849173576956865857817557706508002294247904104549285381906351580845405691394608528634002572420600214624650976984482681501609196333885626416453823165859211669509836788076550159181917054995117169521403449867945990760991467758020797818521363902336273096498701944478098078240858477205294, 164685563234119462279232147349411140021567294722371052287002283385585649325285059801357263730880785579111846021083843920758909427524773571909192829237378642453944942360820491898611381834021084890362502624329553075789839427508705625586576674025928778213666317687295991067214864089117220552987061349682382344575, 65499683593403862634039774674168980572031518784057242026107437168782425245839496850029564972988252566491549034181)
private theorem hStep16 : bitsStep 785834479337061172161172775067006502267903603336 [true, false, false, true, false, true, false, true, false, true] = 804694506841150640293040921668614658322333289816661 ∧ ballStep bState16 [true, false, false, true, false, true, false, true, false, true] = bState17 := by decide
private def bState18 : ComplexBall := (-79632469140711204599922269043753984384208670832319782693160712225960752836313277094342993254891448958056782609729724979350223512450444604074432562222499136403164700221112600703872598995889202361772870224389424505636213770923327798119056800839945750044584416673017434918330120987228229485161927922584905356053, 161169711577159202299775029705560899357124218846706097231218222392893779031486557451712755818460999945293045055383507310229904097930774237011671657796293239749117066818861110909015730951413958095666543747764245495610625868205253193620449409996008954618830530906428797287875469238219279178177121569775074260770, 1091577339674104801698129203945078697112754428427196094448979038463598014460081558110225977385179650543282457943222607145)
private theorem hStep17 : bitsStep 804694506841150640293040921668614658322333289816661 [true, true, false, false, true, false, true, true, true, true] = 824007175005338255660073903788661410122069288772261679 ∧ ballStep bState17 [true, true, false, false, true, false, true, true, true, true] = bState18 := by decide
private def bState19 : ComplexBall := (153476017343890720979002208842870445166738432092978741701792370739246586671744364608551324234464823536128688163772297316500212027143888455582472188516023405812807521281003464138963346532833017167691234183629515170709780875788914143820647836793832452655950307062799849339783390617121717307463674915843281818024, 93606186609479834659416529170040228926740303367980360368084303824427901917089310425420705981087355841472574484377386461392942600492405562666731064507482445332716749670502804182224588858990322102610299883651684571246860719227467651551115602695897089022498677930618521166161027511134815056172343659971038173190, 5600627292860464815185988303509807169016575976535311045001074074281314399163235620125688791779888419598114748192430035908107453)
private theorem hStep18 : bitsStep 824007175005338255660073903788661410122069288772261679 [true, true, false, false, false, true, false, false, true, true] = 843783347205466373795915677479589283964998951702795960083 ∧ ballStep bState18 [true, true, false, false, false, true, false, false, true, true] = bState19 := by decide
private def bState20 : ComplexBall := (27243562382121444605328939222475103583478307508096877057885863394937451248443297824070273451722460164822205371250082583023034225730343868714732009381488415425717221944721121317147184336633969633440855196241884083812170933111694391874925517458741026739225414627428594516650395794922168418601967224085561668893, -177692977857996584983969989554084002365377244330035446661845897397995202839779062341830441157974464633305849520775323543840291463766170147912199549885141810479299864081239977171838068241254783180429011038620251754905649573007405285001294352138633837584102221027658017376337675345285463497581783013393069969904, 111249719969776695218637809619152943661150245109446111776362766656328628084519687566106224759931431797744084926472941883076699667153197)
private theorem hStep19 : bitsStep 843783347205466373795915677479589283964998951702795960083 [false, true, true, true, true, false, true, true, false, true] = 864034147538397566767017653739099426780158926543663063125485 ∧ ballStep bState19 [false, true, true, true, true, false, true, true, false, true] = bState20 := by decide
private def bState21 : ComplexBall := (-179039645285879197995212259879104922682706006191455329985308415904573986643397145230490299525039678244657358071985206732087447285107819196183054787137681033885341839211654868257074654715811647068684028797793856495892847750828254789952785155739999927827870733266851372020370356063651379808686728324350076136927, -16180589829099617068536763472717350607087143342364873769613847631925207079369023802477647758526098450233072257583492092586678063729703230508718813747584469892731356614796775177347971918848018481710904469920263052140146810010502392211903125026359632355637736218956511993655820121204531554706260800346878101917, 370338659097597994287840571265232325435084675045203953108694996300151107021629850973682328699894542929114755921076805434558634684609488208155)
private theorem hStep20 : bitsStep 864034147538397566767017653739099426780158926543663063125485 [false, false, true, false, true, true, false, true, true, false] = 884770967079319108369426077428837813022882740780710976640496822 ∧ ballStep bState20 [false, false, true, false, true, true, false, true, true, false] = bState21 := by decide
private def bState22 : ComplexBall := (-45017981211278626896175974940031453507877290255979105176440771960265589466230198214107569901920927318531319937925467928264095806042518082337773393503382725517979911488363383346508070728150671326420589090869347671768546659334447174495653772869063949012123683806229809980569087019124703546288078132001900000918, 174041338304932520515488390501209676672067477907087134247950305056795932825375736410534686574990656409142307820142779547431576640504126205971527895620325770478912500286422498061468036669108368145043843025528800257230924871248291694805504779942926499064063681583127458737930201229932694575990520056917273472543, 367066972995992952777234642623289553664750792280019922122110757772707949508116703394344626562279606999766847803200624687395513119156333528606044059)
private theorem hStep21 : bitsStep 884770967079319108369426077428837813022882740780710976640496822 [true, false, false, false, false, false, false, true, false, true] = 906005470289222766970292303287129920535431926559448040079868746245 ∧ ballStep bState21 [true, false, false, false, false, false, false, true, false, true] = bState22 := by decide
private def bState23 : ComplexBall := (179769313486231590772930519078902473361797697894230657273430081157732675805500963132708477322407536021120113879871393357658789768814416622492433723177124144339131182252416102482931879188871585293714195777955749268905479959625047622283566761191142903619957168063742925306513344772312498307964518584136761156561, -12196057271986460677756809624598305038605975516805609642570835238976963399294086428028760085034507073532742774724158926552959049256629084147317407782128991055790625199344318039352326793615168219628705866320675617346535769520575348782770121, 409010167630993189755655754615149308597252529205684881403796343783458100343170898457810245111235435656819112054603810337805889227788039975559155543449473)
private theorem hStep22 : bitsStep 906005470289222766970292303287129920535431926559448040079868746245 [false, true, false, true, false, false, false, false, false, true] = 927749601576164113377579318566021038628282292796874793041785596155201 ∧ ballStep bState22 [false, true, false, true, false, false, false, false, false, true] = bState23 := by decide
private theorem hCertNeg : 25 * (order6UnitKickFirstNegIndex : Int) * (dyadicScale - bState23.1 + bState23.2.2) + (bState23.2.1 + bState23.2.2) < 0 := by decide

private theorem bState23_valid : BallValid order6UnitKickFirstNegIndex bState23 := by
  have hv0 : BallValid 0 (dyadicScale, 0, 0) := by unfold BallValid; decide
  have hv1 : BallValid 550 bState1 := by
    have h := ballStep_valid [true, false, false, false, true, false, false, true, true, false] _ _ hv0
    rw [hStep0.1, hStep0.2] at h
    exact h
  have hv2 : BallValid 563808 bState2 := by
    have h := ballStep_valid [true, false, false, true, true, false, false, false, false, false] _ _ hv1
    rw [hStep1.1, hStep1.2] at h
    exact h
  have hv3 : BallValid 577339994 bState3 := by
    have h := ballStep_valid [true, false, false, true, false, true, true, false, true, false] _ _ hv2
    rw [hStep2.1, hStep2.2] at h
    exact h
  have hv4 : BallValid 591196154330 bState4 := by
    have h := ballStep_valid [false, true, true, true, false, true, true, false, true, false] _ _ hv3
    rw [hStep3.1, hStep3.2] at h
    exact h
  have hv5 : BallValid 605384862034879 bState5 := by
    have h := ballStep_valid [true, true, true, false, true, true, true, true, true, true] _ _ hv4
    rw [hStep4.1, hStep4.2] at h
    exact h
  have hv6 : BallValid 619914098723716573 bState6 := by
    have h := ballStep_valid [false, true, true, true, false, true, true, true, false, true] _ _ hv5
    rw [hStep5.1, hStep5.2] at h
    exact h
  have hv7 : BallValid 634792037093085771104 bState7 := by
    have h := ballStep_valid [false, true, false, true, true, false, false, false, false, false] _ _ hv6
    rw [hStep6.1, hStep6.2] at h
    exact h
  have hv8 : BallValid 650027045983319829611275 bState8 := by
    have h := ballStep_valid [true, true, false, false, false, false, true, false, true, true] _ _ hv7
    rw [hStep7.1, hStep7.2] at h
    exact h
  have hv9 : BallValid 665627695086919505521945862 bState9 := by
    have h := ballStep_valid [false, true, false, false, false, false, false, true, true, false] _ _ hv8
    rw [hStep8.1, hStep8.2] at h
    exact h
  have hv10 : BallValid 681602759769005573654472563439 bState10 := by
    have h := ballStep_valid [true, false, true, true, true, false, true, true, true, true] _ _ hv9
    rw [hStep9.1, hStep9.2] at h
    exact h
  have hv11 : BallValid 697961226003461707422179904962261 bState11 := by
    have h := ballStep_valid [true, false, true, true, false, true, false, true, false, true] _ _ hv10
    rw [hStep10.1, hStep10.2] at h
    exact h
  have hv12 : BallValid 714712295427544788400312222681356163 bState12 := by
    have h := ballStep_valid [true, true, true, false, false, false, false, false, true, true] _ _ hv11
    rw [hStep11.1, hStep11.2] at h
    exact h
  have hv13 : BallValid 731865390517805863321919716025708711024 bState13 := by
    have h := ballStep_valid [false, false, false, true, true, true, false, false, false, false] _ _ hv12
    rw [hStep12.1, hStep12.2] at h
    exact h
  have hv14 : BallValid 749430159890233204041645789210325720088866 bState14 := by
    have h := ballStep_valid [false, true, false, false, true, false, false, false, true, false] _ _ hv13
    rw [hStep13.1, hStep13.2] at h
    exact h
  have hv15 : BallValid 767416483727598800938645288151373537370999612 bState15 := by
    have h := ballStep_valid [true, true, false, false, true, true, true, true, false, false] _ _ hv14
    rw [hStep14.1, hStep14.2] at h
    exact h
  have hv16 : BallValid 785834479337061172161172775067006502267903603336 bState16 := by
    have h := ballStep_valid [true, false, true, false, false, false, true, false, false, false] _ _ hv15
    rw [hStep15.1, hStep15.2] at h
    exact h
  have hv17 : BallValid 804694506841150640293040921668614658322333289816661 bState17 := by
    have h := ballStep_valid [true, false, false, true, false, true, false, true, false, true] _ _ hv16
    rw [hStep16.1, hStep16.2] at h
    exact h
  have hv18 : BallValid 824007175005338255660073903788661410122069288772261679 bState18 := by
    have h := ballStep_valid [true, true, false, false, true, false, true, true, true, true] _ _ hv17
    rw [hStep17.1, hStep17.2] at h
    exact h
  have hv19 : BallValid 843783347205466373795915677479589283964998951702795960083 bState19 := by
    have h := ballStep_valid [true, true, false, false, false, true, false, false, true, true] _ _ hv18
    rw [hStep18.1, hStep18.2] at h
    exact h
  have hv20 : BallValid 864034147538397566767017653739099426780158926543663063125485 bState20 := by
    have h := ballStep_valid [false, true, true, true, true, false, true, true, false, true] _ _ hv19
    rw [hStep19.1, hStep19.2] at h
    exact h
  have hv21 : BallValid 884770967079319108369426077428837813022882740780710976640496822 bState21 := by
    have h := ballStep_valid [false, false, true, false, true, true, false, true, true, false] _ _ hv20
    rw [hStep20.1, hStep20.2] at h
    exact h
  have hv22 : BallValid 906005470289222766970292303287129920535431926559448040079868746245 bState22 := by
    have h := ballStep_valid [true, false, false, false, false, false, false, true, false, true] _ _ hv21
    rw [hStep21.1, hStep21.2] at h
    exact h
  have hv23 : BallValid 927749601576164113377579318566021038628282292796874793041785596155201 bState23 := by
    have h := ballStep_valid [false, true, false, true, false, false, false, false, false, true] _ _ hv22
    rw [hStep22.1, hStep22.2] at h
    exact h
  exact hv23

private theorem closedForm_neg_of_ballValid (n : Nat) (b : ComplexBall)
    (hv : BallValid n b)
    (hCert : 25 * (n : Int) * (dyadicScale - b.1 + b.2.2) + (b.2.1 + b.2.2) < 0) :
    order6UnitKickClosedForm n < 0 := by
  rcases b with ⟨cx, cy, r⟩
  unfold BallValid at hv
  dsimp only at hv hCert
  rcases hv with ⟨hr, hx, hy⟩
  unfold order6UnitKickClosedForm
  dsimp only
  have hDpos : 0 < (25 : Int) ^ n := pow25_pos n
  have hSpos : 0 < dyadicScale := dyadicScale_pos
  generalize (25 : Int) ^ n = D at hDpos hx hy ⊢
  generalize (gaussianPythagoreanPow n).1 = A at hx ⊢
  generalize (gaussianPythagoreanPow n).2 = C at hy ⊢
  generalize dyadicScale = S at hSpos hx hy hCert ⊢
  have hxLow : -(r * D) ≤ S * A - cx * D := by
    unfold intAbsVal at hx; split at hx <;> omega
  have hyHigh : S * C - cy * D ≤ r * D := by
    unfold intAbsVal at hy; split at hy <;> omega
  have hTerm1 : S * (D - A) ≤ (S - cx + r) * D := by grind
  have hTerm2 : S * C ≤ (cy + r) * D := by grind
  have hNnonneg : 0 ≤ (25 : Int) * (n : Int) := by omega
  have hScaled : S * (25 * (n : Int) * (D - A) + C) ≤
      (25 * (n : Int) * (S - cx + r) + (cy + r)) * D := by
    have hm1 : (25 * (n : Int)) * (S * (D - A)) ≤ (25 * (n : Int)) * ((S - cx + r) * D) :=
      Int.mul_le_mul_of_nonneg_left hTerm1 hNnonneg
    grind
  have hRhsNeg : (25 * (n : Int) * (S - cx + r) + (cy + r)) * D < 0 := by
    have hNegPos : (25 * (n : Int) * (S - cx + r) + (cy + r)) * D < 0 * D :=
      Int.mul_lt_mul_of_pos_right hCert hDpos
    simpa using hNegPos
  have hLhsNeg : S * (25 * (n : Int) * (D - A) + C) < 0 := Int.lt_of_le_of_lt hScaled hRhsNeg
  by_cases hAns : 25 * (n : Int) * (D - A) + C < 0
  · exact hAns
  · have hGe : 0 ≤ 25 * (n : Int) * (D - A) + C := by omega
    have hProdGe : 0 ≤ S * (25 * (n : Int) * (D - A) + C) := Int.mul_nonneg (Int.le_of_lt hSpos) hGe
    omega


/-- **Challenge Theorem 6 (All-`n` Closed Form & 69-Digit Sign Flip of Variant B `B_0 = 1`):**
Proves that `listRecurrence order6PythagoreanCoeffs order6UnitKickInit n` equals
`order6UnitKickClosedForm n` for **every** `n : Nat`, and certifies via 1024-bit dyadic-ball
binary exponentiation that after staying positive across `9.277 × 10^68` steps, the shift-register
recurrence flips strictly negative (`< 0`) at the 69-digit convergent `order6UnitKickFirstNegIndex`
(producing a negative integer of `~1.296 × 10^70` decimal digits). -/
theorem order6_unit_kick_negative_at_69_digit_convergent :
    (∀ n : Nat,
      listRecurrence order6PythagoreanCoeffs order6UnitKickInit n =
        order6UnitKickClosedForm n) ∧
    listRecurrence order6PythagoreanCoeffs order6UnitKickInit
      order6UnitKickFirstNegIndex < 0 := by
  refine ⟨order6_unit_kick_listRecurrence_eq_closedForm, ?_⟩
  rw [order6_unit_kick_listRecurrence_eq_closedForm]
  exact closedForm_neg_of_ballValid order6UnitKickFirstNegIndex bState23 bState23_valid hCertNeg

/-- Exact `6 × 6` integer Hankel determinant of a sequence `u : Nat → Int` modulo `7`,
expanded along permutations so minimal recurrence order `6` is kernel-certified in pure `Init`. -/
def hankel6DetMod7 (u : Nat → Int) : Int :=
  let a : Nat → Nat → Int := fun i j => (u (i + j)).emod 7
  let det3 (r0 r1 r2 c0 c1 c2 : Nat) : Int :=
    a r0 c0 * (a r1 c1 * a r2 c2 - a r1 c2 * a r2 c1) -
    a r0 c1 * (a r1 c0 * a r2 c2 - a r1 c2 * a r2 c0) +
    a r0 c2 * (a r1 c0 * a r2 c1 - a r1 c1 * a r2 c0)
  -- Laplace 3×3 expansion along rows {0, 1, 2} over all 20 3-element column subsets of {0..5}
  let term (c0 c1 c2 d0 d1 d2 sgn : Int) (ic0 ic1 ic2 id0 id1 id2 : Nat) : Int :=
    let _ := (c0, c1, c2, d0, d1, d2)
    sgn * det3 0 1 2 ic0 ic1 ic2 * det3 3 4 5 id0 id1 id2
  let raw :=
    term 0 1 2 3 4 5   1  0 1 2 3 4 5 +
    term 0 1 3 2 4 5 (-1) 0 1 3 2 4 5 +
    term 0 1 4 2 3 5   1  0 1 4 2 3 5 +
    term 0 1 5 2 3 4 (-1) 0 1 5 2 3 4 +
    term 0 2 3 1 4 5   1  0 2 3 1 4 5 +
    term 0 2 4 1 3 5 (-1) 0 2 4 1 3 5 +
    term 0 2 5 1 3 4   1  0 2 5 1 3 4 +
    term 0 3 4 1 2 5   1  0 3 4 1 2 5 +
    term 0 3 5 1 2 4 (-1) 0 3 5 1 2 4 +
    term 0 4 5 1 2 3   1  0 4 5 1 2 3 +
    term 1 2 3 0 4 5 (-1) 1 2 3 0 4 5 +
    term 1 2 4 0 3 5   1  1 2 4 0 3 5 +
    term 1 2 5 0 3 4 (-1) 1 2 5 0 3 4 +
    term 1 3 4 0 2 5 (-1) 1 3 4 0 2 5 +
    term 1 3 5 0 2 4   1  1 3 5 0 2 4 +
    term 1 4 5 0 2 3 (-1) 1 4 5 0 2 3 +
    term 2 3 4 0 1 5   1  2 3 4 0 1 5 +
    term 2 3 5 0 1 4 (-1) 2 3 5 0 1 4 +
    term 2 4 5 0 1 3   1  2 4 5 0 1 3 +
    term 3 4 5 0 1 2 (-1) 3 4 5 0 1 2
  raw.emod 7

/-- **Minimal Order-6 Hankel Certificate (`det H ≡ 6 mod 7`):**
Certifies that the `6 × 6` Hankel matrix `H_{i,j} = u_{i+j}` (`0 ≤ i, j < 6`) of Variant B (`B_0 = 1`)
has determinant congruent to `6 ≠ 0 (mod 7)`, proving full rank `6` over `ℚ` and ruling out any
lower-order (`≤ 5`) linear recurrence representation. -/
theorem order6_unit_kick_hankel_det_mod7_eq_six :
    hankel6DetMod7 (listRecurrence order6PythagoreanCoeffs order6UnitKickInit) = 6 ∧
    hankel6DetMod7 (listRecurrence order6PythagoreanCoeffs order6UnitKickInit) ≠ 0 := by
  decide

/-! ## Challenge Theorems 7 & 8: 69-Digit Minimality, Composite Multiple `2 * q_497`, and Variant C -/

private theorem gPow_eq_gaussianPythagoreanPow :
    ∀ n : Nat, Minimality.gPow n = gaussianPythagoreanPow n
  | 0 => rfl
  | n + 1 => by
      simp only [Minimality.gPow, gaussianPythagoreanPow, gPow_eq_gaussianPythagoreanPow n]

private theorem unitKickCF_eq_closedForm (n : Nat) :
    Minimality.unitKickCF n = order6UnitKickClosedForm n := by
  unfold Minimality.unitKickCF Minimality.pow25 order6UnitKickClosedForm
  rw [gPow_eq_gaussianPythagoreanPow n]

private theorem variantCCF_eq_closedForm (n : Nat) :
    Minimality.variantCCF n = order6VariantCClosedForm n := by
  unfold Minimality.variantCCF Minimality.pow25 order6VariantCClosedForm
  rw [gPow_eq_gaussianPythagoreanPow n]

private theorem order6_variant_c_step_eq (n : Nat) :
    order6VariantCClosedForm (n + 6) =
      -244140625 * order6VariantCClosedForm n +
      8593750 * order6VariantCClosedForm (n + 1) +
      (-419375) * order6VariantCClosedForm (n + 2) +
      37300 * order6VariantCClosedForm (n + 3) +
      (-671) * order6VariantCClosedForm (n + 4) +
      22 * order6VariantCClosedForm (n + 5) := by
  unfold order6VariantCClosedForm
  have hp1 : (25 : Int) ^ (n + 1) = (25 : Int) ^ n * 25 := Int.pow_succ 25 n
  have hp2 : (25 : Int) ^ (n + 2) = (25 : Int) ^ (n + 1) * 25 := Int.pow_succ 25 (n + 1)
  have hp3 : (25 : Int) ^ (n + 3) = (25 : Int) ^ (n + 2) * 25 := Int.pow_succ 25 (n + 2)
  have hp4 : (25 : Int) ^ (n + 4) = (25 : Int) ^ (n + 3) * 25 := Int.pow_succ 25 (n + 3)
  have hp5 : (25 : Int) ^ (n + 5) = (25 : Int) ^ (n + 4) * 25 := Int.pow_succ 25 (n + 4)
  have hp6 : (25 : Int) ^ (n + 6) = (25 : Int) ^ (n + 5) * 25 := Int.pow_succ 25 (n + 5)
  have hc1 : ((n + 1 : Nat) : Int) = (n : Int) + 1 := by omega
  have hc2 : ((n + 2 : Nat) : Int) = (n : Int) + 2 := by omega
  have hc3 : ((n + 3 : Nat) : Int) = (n : Int) + 3 := by omega
  have hc4 : ((n + 4 : Nat) : Int) = (n : Int) + 4 := by omega
  have hc5 : ((n + 5 : Nat) : Int) = (n : Int) + 5 := by omega
  have hc6 : ((n + 6 : Nat) : Int) = (n : Int) + 6 := by omega
  simp only [gaussianPythagoreanPow, hp1, hp2, hp3, hp4, hp5, hp6, hc1, hc2, hc3, hc4, hc5, hc6]
  grind

private theorem iterStep_stateWindow_variant_c (n : Nat) :
    iterStep (recurrenceStep order6PythagoreanCoeffs) n order6VariantCInit =
      stateWindow order6VariantCClosedForm n := by
  have h0 : order6VariantCInit = stateWindow order6VariantCClosedForm 0 := by decide
  rw [h0]
  have hGen : ∀ (k m : Nat),
      iterStep (recurrenceStep order6PythagoreanCoeffs) k (stateWindow order6VariantCClosedForm m) =
        stateWindow order6VariantCClosedForm (m + k) := by
    intro k
    induction k with
    | zero => intro m; simp [iterStep]
    | succ k ih =>
        intro m
        rw [iterStep]
        have hStep : recurrenceStep order6PythagoreanCoeffs (stateWindow order6VariantCClosedForm m) =
            stateWindow order6VariantCClosedForm (m + 1) := by
          simp only [recurrenceStep, stateWindow, order6PythagoreanCoeffs, List.tail_cons,
            List.zipWith_cons_cons, List.zipWith_nil_right, listSumInt, List.cons_append, List.nil_append]
          have hRec := order6_variant_c_step_eq m
          have hm1 : m + 1 + 1 = m + 2 := by omega
          have hm2 : m + 1 + 2 = m + 3 := by omega
          have hm3 : m + 1 + 3 = m + 4 := by omega
          have hm4 : m + 1 + 4 = m + 5 := by omega
          have hm5 : m + 1 + 5 = m + 6 := by omega
          rw [hm1, hm2, hm3, hm4, hm5]
          congr 1; congr 1; congr 1; congr 1; congr 1; congr 1
          omega
        rw [hStep, ih (m + 1)]
        have hAssoc : m + 1 + k = m + (k + 1) := by omega
        rw [hAssoc]
  have hFinal := hGen n 0
  rw [Nat.zero_add] at hFinal
  exact hFinal

private theorem order6_variant_c_listRecurrence_eq_closedForm (n : Nat) :
    listRecurrence order6PythagoreanCoeffs order6VariantCInit n =
      order6VariantCClosedForm n := by
  unfold listRecurrence
  rw [iterStep_stateWindow_variant_c]
  rfl

/-- **Challenge Theorem 7 (Exact 69-Digit First-Negative Minimality & 242-Digit Composite Multiple):**
Proves end-to-end in pure `Init` that:
1. `u_0 = 0`;
2. `u_n > 0` for **every** integer index `1 ≤ n < q_149` across all `9.277 × 10^68` steps,
   certifying that the 69-digit convergent `order6UnitKickFirstNegIndex` (`q_149`) is the
   **exact first** negative index of Variant B (`B_0 = 1`);
3. `u_{q_149} < 0`; and
4. Variant B is also strictly negative at the 242-digit composite non-convergent multiple
   `2 * q_497` (`2 * order6UnitKickQ497`, where `a_498 = 353 > 4 * 25π`). -/
theorem order6_unit_kick_first_negative_minimality_and_composite_multiple :
    listRecurrence order6PythagoreanCoeffs order6UnitKickInit 0 = 0 ∧
    (∀ n : Nat, 1 ≤ n → n < order6UnitKickFirstNegIndex →
      0 < listRecurrence order6PythagoreanCoeffs order6UnitKickInit n) ∧
    listRecurrence order6PythagoreanCoeffs order6UnitKickInit
      order6UnitKickFirstNegIndex < 0 ∧
    listRecurrence order6PythagoreanCoeffs order6UnitKickInit
      (2 * order6UnitKickQ497) < 0 := by
  refine ⟨by decide, ?_, order6_unit_kick_negative_at_69_digit_convergent.2, ?_⟩
  · intro n hn1 hnlt
    rw [order6_unit_kick_listRecurrence_eq_closedForm n, ← unitKickCF_eq_closedForm n]
    exact Minimality.unitKick_pos_below_q149 n hn1 hnlt
  · rw [order6_unit_kick_listRecurrence_eq_closedForm (2 * order6UnitKickQ497),
      ← unitKickCF_eq_closedForm (2 * order6UnitKickQ497)]
    exact Minimality.unitKick_neg_at_two_mul_q497

/-- **Challenge Theorem 8 (All-`n` Closed Form & Exact 1st and 2nd Negative Indices of Variant C):**
Proves end-to-end in pure `Init` that inhomogeneous Variant C (`u_0 = 188 > 0`, shifting the
phase target to `arg((5 + 12i)/13)`):
1. Matches `order6VariantCClosedForm n` for **every** `n : Nat`;
2. Satisfies `u_n > 0` for **every** `0 ≤ n < 27,513,881` and flips strictly negative at
   `order6VariantCFirstNegIndex = 27,513,881` (exact 1st negative index);
3. Satisfies `u_n > 0` for **every** `27,513,881 < n < 1,563,788,298,087` across `1.56 × 10^12`
   steps and flips strictly negative again at `order6VariantCSecondNegIndex = 1,563,788,298,087`
   (exact 2nd negative index). -/
theorem order6_variant_c_first_and_second_negative_indices :
    (∀ n : Nat,
      listRecurrence order6PythagoreanCoeffs order6VariantCInit n =
        order6VariantCClosedForm n) ∧
    (∀ n : Nat, n < order6VariantCFirstNegIndex →
      0 < listRecurrence order6PythagoreanCoeffs order6VariantCInit n) ∧
    listRecurrence order6PythagoreanCoeffs order6VariantCInit
      order6VariantCFirstNegIndex < 0 ∧
    (∀ n : Nat, order6VariantCFirstNegIndex < n → n < order6VariantCSecondNegIndex →
      0 < listRecurrence order6PythagoreanCoeffs order6VariantCInit n) ∧
    listRecurrence order6PythagoreanCoeffs order6VariantCInit
      order6VariantCSecondNegIndex < 0 := by
  have hMain := Minimality.variantC_exact_first_and_second_negatives
  refine ⟨order6_variant_c_listRecurrence_eq_closedForm, ?_, ?_, ?_, ?_⟩
  · intro n hn
    rw [order6_variant_c_listRecurrence_eq_closedForm n, ← variantCCF_eq_closedForm n]
    exact hMain.1 n hn
  · rw [order6_variant_c_listRecurrence_eq_closedForm order6VariantCFirstNegIndex,
      ← variantCCF_eq_closedForm order6VariantCFirstNegIndex]
    exact hMain.2.1
  · intro n hgt hlt
    rw [order6_variant_c_listRecurrence_eq_closedForm n, ← variantCCF_eq_closedForm n]
    exact hMain.2.2.1 n hgt hlt
  · rw [order6_variant_c_listRecurrence_eq_closedForm order6VariantCSecondNegIndex,
      ← variantCCF_eq_closedForm order6VariantCSecondNegIndex]
    exact hMain.2.2.2

/-- **Minimal Order-6 Hankel Certificate for Variant C (`det H ≢ 0 mod 11`):**
Certifies that the `6 × 6` Hankel matrix `H_{i,j} = u_{i+j}` (`0 ≤ i, j < 6`) of Variant C
has nonzero determinant over `ℚ` (checked mod 7 / mod 11 via nonzero mod-11 determinant),
ruling out any lower-order (`≤ 5`) linear recurrence representation. -/
def hankel6DetMod11 (u : Nat → Int) : Int :=
  let a : Nat → Nat → Int := fun i j => (u (i + j)).emod 11
  let det3 (r0 r1 r2 c0 c1 c2 : Nat) : Int :=
    a r0 c0 * (a r1 c1 * a r2 c2 - a r1 c2 * a r2 c1) -
    a r0 c1 * (a r1 c0 * a r2 c2 - a r1 c2 * a r2 c0) +
    a r0 c2 * (a r1 c0 * a r2 c1 - a r1 c1 * a r2 c0)
  let term (sgn : Int) (ic0 ic1 ic2 id0 id1 id2 : Nat) : Int :=
    sgn * det3 0 1 2 ic0 ic1 ic2 * det3 3 4 5 id0 id1 id2
  let raw :=
    term   1  0 1 2 3 4 5 + term (-1) 0 1 3 2 4 5 +
    term   1  0 1 4 2 3 5 + term (-1) 0 1 5 2 3 4 +
    term   1  0 2 3 1 4 5 + term (-1) 0 2 4 1 3 5 +
    term   1  0 2 5 1 3 4 + term   1  0 3 4 1 2 5 +
    term (-1) 0 3 5 1 2 4 + term   1  0 4 5 1 2 3 +
    term (-1) 1 2 3 0 4 5 + term   1  1 2 4 0 3 5 +
    term (-1) 1 2 5 0 3 4 + term (-1) 1 3 4 0 2 5 +
    term   1  1 3 5 0 2 4 + term (-1) 1 4 5 0 2 3 +
    term   1  2 3 4 0 1 5 + term (-1) 2 3 5 0 1 4 +
    term   1  2 4 5 0 1 3 + term (-1) 3 4 5 0 1 2
  raw.emod 11

theorem order6_variant_c_hankel_det_mod11_nonzero :
    hankel6DetMod11 (listRecurrence order6PythagoreanCoeffs order6VariantCInit) ≠ 0 := by
  decide

end SkolemSpecBridge
