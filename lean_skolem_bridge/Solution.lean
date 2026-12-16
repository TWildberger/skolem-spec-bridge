module

/-!
# Verified Solution Discharging All Five Skolem Specification & Audit Challenges (`Solution.lean`)

Public definitions match `Challenge.lean` byte-for-byte up to the first theorem header, and all
five challenge theorems are proved with zero `sorry`, zero custom axioms outside standard Lean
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
      exact ⟨k', by omega, hk'0⟩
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

end SkolemSpecBridge
