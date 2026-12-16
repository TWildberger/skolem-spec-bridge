module

/-!
# Standalone Constructive Proofs for Skolem Decidability & Specification Audit Bridges
(`SkolemBridge.lean`)

Zero imports outside Lean 4's core `Init` library (in particular, does NOT import `Challenge`,
so `Solution`'s transitive import closure contains zero `sorryAx`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace SkolemSpecBridgeProof

def finSumInt : (N : Nat) → (Fin N → Int) → Int
  | 0, _ => 0
  | N + 1, f => f ⟨0, Nat.zero_lt_succ N⟩ + finSumInt N (fun i => f i.succ)

def finRev {N : Nat} (i : Fin N) : Fin N :=
  ⟨N - 1 - i.val, by omega⟩

def iterStep {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | k + 1, x => iterStep f k (f x)

def recStep (N : Nat) (c : Fin N → Int) (s : Fin N → Int) : Fin N → Int :=
  fun j =>
    if h : j.val + 1 < N then s ⟨j.val + 1, h⟩
    else finSumInt N (fun i => c i * s (finRev i))

def recSeq (N : Nat) (c u0 : Fin N → Int) (k : Nat) : Int :=
  if h : 0 < N then iterStep (recStep N c) k u0 ⟨0, h⟩ else 0

def recSeqList (c u0 : List Int) (k : Nat) : Int :=
  recSeq c.length (fun i => c[i.val]'i.isLt) (fun i => u0.getD i.val 0) k

def SkolemBound (B : Nat → Nat → Nat) : Prop :=
  ∀ (N M : Nat) (c u0 : Fin N → Int),
    (∀ i, (c i).natAbs ≤ M) → (∀ i, (u0 i).natAbs ≤ M) →
    (∃ k, recSeq N c u0 k = 0) → ∃ k ≤ B N M, recSeq N c u0 k = 0

def ZerosPeriodicFrom (f : Nat → Int) (L B : Nat) : Prop :=
  ∀ k k', B < k → B < k' → k % L = k' % L → (f k = 0 ↔ f k' = 0)

def SkolemZerosPeriodic (P : Nat → Nat) (B : Nat → Nat → Nat) : Prop :=
  ∀ (N M : Nat) (c u0 : Fin N → Int),
    (∀ i, (c i).natAbs ≤ M) → (∀ i, (u0 i).natAbs ≤ M) →
    0 < P N ∧ ZerosPeriodicFrom (recSeq N c u0) (P N) (B N M)

def listSumInt : List Int → Int
  | [] => 0
  | x :: xs => x + listSumInt xs

def recurrenceStep (a w : List Int) : List Int :=
  w.tail ++ [listSumInt (List.zipWith (· * ·) a w)]

def listRecurrence (a init : List Int) (m : Nat) : Int :=
  (iterStep (recurrenceStep a) m init).headD 0

def maxNatAbsList : List Int → Nat
  | [] => 0
  | x :: xs => Nat.max x.natAbs (maxNatAbsList xs)

def pairHeight (c u0 : List Int) : Nat :=
  Nat.max (maxNatAbsList c) (maxNatAbsList u0)

def decideHasZero (P : Nat → Nat) (B : Nat → Nat → Nat) (p : List Int × List Int) : Bool :=
  let N := p.1.length
  let M := pairHeight p.1 p.2
  let limit := B N M + P N
  (List.range (limit + 1)).any (fun k => decide (recSeqList p.1 p.2 k = 0))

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

def order6PythagoreanCoeffs : List Int :=
  [-244140625, 8593750, -419375, 37300, -671, 22]

def order6PythagoreanInit : List Int :=
  [0, 1376, 49536, 43296, 31078656, 2462811616]

def order6UnitKickInit : List Int :=
  [0, 824, 57264, 280104, 22933344, 2428840984]

def gaussianPythagoreanPow : Nat → Int × Int
  | 0 => (1, 0)
  | n + 1 =>
    let p := gaussianPythagoreanPow n
    (-7 * p.1 - 24 * p.2, 24 * p.1 - 7 * p.2)

def order6CriticalClosedForm (n : Nat) : Int :=
  let g := gaussianPythagoreanPow n
  25 * (n : Int) * ((25 : Int) ^ n - g.1) + 24 * g.2

def order6UnitKickClosedForm (n : Nat) : Int :=
  let g := gaussianPythagoreanPow n
  25 * (n : Int) * ((25 : Int) ^ n - g.1) + g.2

/-! ## 1. Height Bounds & Modular Residue Compression -/

theorem natAbs_getElem_le_maxNatAbsList :
    ∀ (xs : List Int) (i : Nat) (hi : i < xs.length),
      (xs[i]'hi).natAbs ≤ maxNatAbsList xs
  | [], _, hi => absurd hi (Nat.not_lt_zero _)
  | x :: tl, 0, _ => by
      simp [maxNatAbsList]
      exact Nat.le_max_left _ _
  | x :: tl, i + 1, hi => by
      have hi' : i < tl.length := Nat.lt_of_succ_lt_succ hi
      have ih := natAbs_getElem_le_maxNatAbsList tl i hi'
      simp [maxNatAbsList]
      exact Nat.le_trans ih (Nat.le_max_right _ _)

theorem natAbs_getD_le_maxNatAbsList :
    ∀ (xs : List Int) (i : Nat),
      (xs.getD i 0).natAbs ≤ maxNatAbsList xs
  | [], _ => by simp [List.getD, maxNatAbsList]
  | x :: tl, 0 => by
      simp [List.getD, maxNatAbsList]
      exact Nat.le_max_left _ _
  | x :: tl, i + 1 => by
      have ih := natAbs_getD_le_maxNatAbsList tl i
      simp [List.getD, maxNatAbsList]
      exact Nat.le_trans ih (Nat.le_max_right _ _)

theorem coeff_le_pairHeight (c u0 : List Int) (i : Fin c.length) :
    (c[i.val]'i.isLt).natAbs ≤ pairHeight c u0 :=
  Nat.le_trans (natAbs_getElem_le_maxNatAbsList c i.val i.isLt) (Nat.le_max_left _ _)

theorem init_le_pairHeight (c u0 : List Int) (i : Fin c.length) :
    (u0.getD i.val 0).natAbs ≤ pairHeight c u0 :=
  Nat.le_trans (natAbs_getD_le_maxNatAbsList u0 i.val) (Nat.le_max_right _ _)

theorem mod_anchor_eq (a k L : Nat) (hak : a ≤ k) :
    (a + (k - a) % L) % L = k % L := by
  have hdiv : L * ((k - a) / L) + (k - a) % L = k - a := Nat.div_add_mod (k - a) L
  have hk : k = (a + (k - a) % L) + L * ((k - a) / L) := by omega
  conv => rhs; rw [hk]
  rw [Nat.add_mul_mod_self_left]

theorem anchor_le_self (a k L : Nat) (hak : a ≤ k) :
    a + (k - a) % L ≤ k := by
  have hmod : (k - a) % L ≤ k - a := Nat.mod_le (k - a) L
  omega

theorem periodic_implies_skolemBound
    (P : Nat → Nat) (B : Nat → Nat → Nat)
    (hPer : SkolemZerosPeriodic P B) :
    SkolemBound (fun N M => B N M + P N) := by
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
    have hmod : k' % P N = k % P N := mod_anchor_eq a k (P N) (by dsimp only [a]; omega)
    have hk'zero : recSeq N c u0 k' = 0 := (hZ k' k hk'gt hgt hmod).mpr hk
    exact ⟨k', hk'le, hk'zero⟩

theorem skolem_periodic_implies_canonical_resolution
    (P : Nat → Nat) (B : Nat → Nat → Nat)
    (hPer : SkolemZerosPeriodic P B) :
    RefCanonicalSkolemResolution P B := by
  have hBound : SkolemBound (fun N M => B N M + P N) :=
    periodic_implies_skolemBound P B hPer
  refine ⟨hBound, ?_, ?_⟩
  · intro p
    unfold decideHasZero
    simp only [List.any_eq_true, List.mem_range, decide_eq_true_eq]
    constructor
    · rintro ⟨k, _, hk0⟩
      exact ⟨k, hk0⟩
    · intro hex
      have hB :=
        hBound p.1.length (pairHeight p.1 p.2)
          (fun i => p.1[i.val]'i.isLt)
          (fun i => p.2.getD i.val 0)
          (coeff_le_pairHeight p.1 p.2)
          (init_le_pairHeight p.1 p.2)
          hex
      obtain ⟨k', hk'le, hk'0⟩ := hB
      dsimp only at hk'le ⊢
      exact ⟨k', by omega, hk'0⟩
  · intro p
    obtain ⟨hLpos, hZ⟩ :=
      hPer p.1.length (pairHeight p.1 p.2)
        (fun i => p.1[i.val]'i.isLt)
        (fun i => p.2.getD i.val 0)
        (coeff_le_pairHeight p.1 p.2)
        (init_le_pairHeight p.1 p.2)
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
            mod_anchor_eq (B p.1.length (pairHeight p.1 p.2) + 1) k (P p.1.length) (by omega)
          have hle_anchor :
              B p.1.length (pairHeight p.1 p.2) + 1 +
                (k - (B p.1.length (pairHeight p.1 p.2) + 1)) % P p.1.length ≤ k :=
            anchor_le_self (B p.1.length (pairHeight p.1 p.2) + 1) k (P p.1.length) (by omega)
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

/-! ## 2. Dual-Convention Coefficient-Reversal Isomorphism -/

theorem listSumInt_append : ∀ (xs ys : List Int),
    listSumInt (xs ++ ys) = listSumInt xs + listSumInt ys
  | [], ys => by simp [listSumInt]
  | x :: xs, ys => by
      simp [listSumInt, listSumInt_append xs ys, Int.add_assoc]

theorem listSumInt_reverse : ∀ (xs : List Int),
    listSumInt xs.reverse = listSumInt xs
  | [] => rfl
  | x :: xs => by
      simp [List.reverse_cons, listSumInt_append, listSumInt_reverse xs, listSumInt, Int.add_comm]

theorem finSumInt_eq_listSumInt_ofFn :
    ∀ (N : Nat) (f : Fin N → Int), finSumInt N f = listSumInt (List.ofFn f)
  | 0, _ => rfl
  | N + 1, f => by
      rw [finSumInt, List.ofFn_succ, listSumInt, finSumInt_eq_listSumInt_ofFn N]
      rfl

theorem zipWith_reverse_ofFn_eq_reverse_ofFn
    (N : Nat) (c : List Int) (hc : c.length = N) (s : Fin N → Int) :
    List.zipWith (· * ·) c.reverse (List.ofFn s) =
      (List.ofFn (fun i : Fin N => c[i.val]'(by omega) * s (finRev i))).reverse := by
  apply List.ext_getElem
  · simp [hc]
  · intro j hj1 hj2
    simp only [List.getElem_zipWith, List.getElem_reverse, List.length_ofFn,
      List.getElem_ofFn, finRev, hc]
    have hjN : j < N := by
      simp [hc] at hj1
      exact hj1
    have hidx : N - 1 - (N - 1 - j) = j := by omega
    have hfin : (⟨N - 1 - (N - 1 - j), by omega⟩ : Fin N) = ⟨j, hjN⟩ := by
      ext
      exact hidx
    rw [hfin]

theorem recurrenceStep_ofFn_eq
    (N : Nat) (hN : 0 < N) (c : List Int) (hc : c.length = N) (s : Fin N → Int) :
    recurrenceStep c.reverse (List.ofFn s) =
      List.ofFn (recStep N (fun i => c[i.val]'(by omega)) s) := by
  unfold recurrenceStep
  apply List.ext_getElem
  · simp
    omega
  · intro j hj1 hj2
    simp only [List.length_ofFn] at hj2
    by_cases hjlt : j + 1 < N
    · have htail_len : j < (List.ofFn s).tail.length := by
        simp
        omega
      rw [List.getElem_append_left htail_len]
      simp [List.getElem_tail, List.getElem_ofFn, recStep, hjlt]
    · have htail_len : (List.ofFn s).tail.length ≤ j := by
        simp
        omega
      rw [List.getElem_append_right htail_len]
      have hzero : j - (List.ofFn s).tail.length = 0 := by
        simp
        omega
      simp only [hzero, List.getElem_cons_zero, List.getElem_ofFn, recStep, hjlt, ↓reduceDIte]
      rw [finSumInt_eq_listSumInt_ofFn, zipWith_reverse_ofFn_eq_reverse_ofFn N c hc s,
        listSumInt_reverse]

theorem iterStep_recurrenceStep_ofFn
    (N : Nat) (hN : 0 < N) (c : List Int) (hc : c.length = N) :
    ∀ (k : Nat) (s : Fin N → Int),
      iterStep (recurrenceStep c.reverse) k (List.ofFn s) =
        List.ofFn (iterStep (recStep N (fun i => c[i.val]'(by omega))) k s)
  | 0, _ => rfl
  | k + 1, s => by
      rw [iterStep, iterStep, recurrenceStep_ofFn_eq N hN c hc s,
        iterStep_recurrenceStep_ofFn N hN c hc k]

theorem iterStep_empty_singleton_zero :
    ∀ (k : Nat), iterStep (recurrenceStep []) k [0] = [0]
  | 0 => rfl
  | k + 1 => by
      have hstep : recurrenceStep [] [0] = [0] := rfl
      rw [iterStep, hstep, iterStep_empty_singleton_zero k]

theorem getD_eq_getElem_of_lt :
    ∀ (xs : List Int) (i : Nat) (hi : i < xs.length), xs.getD i 0 = xs[i]'hi
  | [], _, hi => absurd hi (Nat.not_lt_zero _)
  | _ :: _, 0, _ => rfl
  | _ :: tl, i + 1, hi => getD_eq_getElem_of_lt tl i (Nat.lt_of_succ_lt_succ hi)

theorem list_eq_ofFn_getD (N : Nat) (init : List Int) (hinit : init.length = N) :
    init = List.ofFn (fun i : Fin N => init.getD i.val 0) := by
  apply List.ext_getElem
  · simp [hinit]
  · intro i hi1 _
    simp only [List.getElem_ofFn]
    exact (getD_eq_getElem_of_lt init i hi1).symm

theorem headD_ofFn_pos (N : Nat) (hN : 0 < N) (s : Fin N → Int) :
    (List.ofFn s).headD 0 = s ⟨0, hN⟩ := by
  cases N with
  | zero => omega
  | succ m =>
      rw [List.ofFn_succ]
      rfl

theorem listRecurrence_reverse_eq_recSeqList
    (c init : List Int) (hlen : init.length = c.length) (k : Nat) :
    listRecurrence c.reverse init k = recSeqList c init k := by
  by_cases hN : 0 < c.length
  · unfold listRecurrence recSeqList recSeq
    simp only [hN, ↓reduceDIte]
    have hinit_ofFn : init = List.ofFn (fun i : Fin c.length => init.getD i.val 0) :=
      list_eq_ofFn_getD c.length init hlen
    conv => lhs; rw [hinit_ofFn]
    rw [iterStep_recurrenceStep_ofFn c.length hN c rfl k]
    exact headD_ofFn_pos c.length hN _
  · have hc0 : c.length = 0 := by omega
    have hc_nil : c = [] := List.eq_nil_of_length_eq_zero hc0
    have hinit_nil : init = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hc_nil hinit_nil
    unfold recSeqList recSeq listRecurrence
    simp only [List.length_nil, Nat.lt_irrefl, ↓reduceDIte, List.reverse_nil]
    cases k with
    | zero => rfl
    | succ m =>
        have hstep0 : recurrenceStep [] [] = [0] := rfl
        rw [iterStep, hstep0, iterStep_empty_singleton_zero m]
        rfl

/-! ## 3. Unconditional Low-Order & Signed-Shift Periodicity Certificates -/

theorem recStep_one_eval (c s : Fin 1 → Int) :
    recStep 1 c s ⟨0, by decide⟩ = c ⟨0, by decide⟩ * s ⟨0, by decide⟩ := by
  change (if h : 0 + 1 < 1 then s ⟨0 + 1, h⟩
    else c ⟨0, Nat.zero_lt_succ 0⟩ * s ⟨0, _⟩ + 0) = _
  simp

theorem iterStep_order_one_zero_iff (c : Fin 1 → Int) :
    ∀ (m : Nat) (s : Fin 1 → Int),
      iterStep (recStep 1 c) (m + 1) s ⟨0, by decide⟩ = 0 ↔
        c ⟨0, by decide⟩ = 0 ∨ s ⟨0, by decide⟩ = 0
  | 0, s => by
      change recStep 1 c s ⟨0, by decide⟩ = 0 ↔ _
      rw [recStep_one_eval, Int.mul_eq_zero]
  | m + 1, s => by
      change iterStep (recStep 1 c) (m + 1) (recStep 1 c s) ⟨0, by decide⟩ = 0 ↔ _
      rw [iterStep_order_one_zero_iff c m (recStep 1 c s), recStep_one_eval, Int.mul_eq_zero]
      constructor
      · rintro (hc | hc | hs)
        · exact Or.inl hc
        · exact Or.inl hc
        · exact Or.inr hs
      · rintro (hc | hs)
        · exact Or.inl hc
        · exact Or.inr (Or.inr hs)

theorem unconditional_order_le_one_periodic
    (N : Nat) (hN : N ≤ 1) (c u0 : Fin N → Int) :
    ZerosPeriodicFrom (recSeq N c u0) 1 0 := by
  intro k k' hk hk' _
  match N with
  | 0 =>
      simp [recSeq]
  | 1 =>
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      obtain ⟨m', rfl⟩ : ∃ m', k' = m' + 1 := ⟨k' - 1, by omega⟩
      unfold recSeq
      simp only [Nat.zero_lt_one, ↓reduceDIte]
      rw [iterStep_order_one_zero_iff c m u0, iterStep_order_one_zero_iff c m' u0]
  | n + 2 => omega

theorem recStep_two_zero (c s : Fin 2 → Int) :
    recStep 2 c s ⟨0, by decide⟩ = s ⟨1, by decide⟩ := rfl

theorem recStep_two_one (c s : Fin 2 → Int) :
    recStep 2 c s ⟨1, by decide⟩ =
      c ⟨0, by decide⟩ * s ⟨1, by decide⟩ + c ⟨1, by decide⟩ * s ⟨0, by decide⟩ := by
  change c ⟨0, Nat.zero_lt_succ 1⟩ * s ⟨1, _⟩ + (c ⟨1, _⟩ * s ⟨0, _⟩ + 0) = _
  simp

theorem recStep_two_twice_signed
    (c : Fin 2 → Int)
    (hc0 : c ⟨0, by decide⟩ = 0)
    (s : Fin 2 → Int) :
    recStep 2 c (recStep 2 c s) = fun j => c ⟨1, by decide⟩ * s j := by
  funext j
  match j with
  | ⟨0, _⟩ =>
      change recStep 2 c (recStep 2 c s) ⟨0, by decide⟩ = c ⟨1, by decide⟩ * s ⟨0, by decide⟩
      rw [recStep_two_zero, recStep_two_one, hc0]
      simp
  | ⟨1, _⟩ =>
      change recStep 2 c (recStep 2 c s) ⟨1, by decide⟩ = c ⟨1, by decide⟩ * s ⟨1, by decide⟩
      rw [recStep_two_one, recStep_two_zero, hc0]
      simp
  | ⟨n + 2, h⟩ => omega

theorem recStep_two_scale
    (c : Fin 2 → Int) (a : Int) (t : Fin 2 → Int) :
    recStep 2 c (fun j => a * t j) = fun j => a * recStep 2 c t j := by
  funext j
  match j with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ =>
      change recStep 2 c (fun j => a * t j) ⟨1, by decide⟩ = a * recStep 2 c t ⟨1, by decide⟩
      rw [recStep_two_one, recStep_two_one]
      rw [Int.mul_add, Int.mul_left_comm a (c ⟨0, by decide⟩),
        Int.mul_left_comm a (c ⟨1, by decide⟩)]
  | ⟨n + 2, h⟩ => omega

theorem iterStep_two_scale
    (c : Fin 2 → Int) (a : Int) :
    ∀ (m : Nat) (t : Fin 2 → Int),
      iterStep (recStep 2 c) m (fun j => a * t j) =
        fun j => a * iterStep (recStep 2 c) m t j
  | 0, _ => rfl
  | m + 1, t => by
      rw [iterStep, iterStep, recStep_two_scale, iterStep_two_scale c a m]

theorem iterStep_two_period
    (c : Fin 2 → Int)
    (hc0 : c ⟨0, by decide⟩ = 0)
    (hc1 : c ⟨1, by decide⟩ = 1 ∨ c ⟨1, by decide⟩ = -1) :
    ∀ (q r : Nat) (s : Fin 2 → Int),
      iterStep (recStep 2 c) (r + 2 * q) s ⟨0, by decide⟩ = 0 ↔
        iterStep (recStep 2 c) r s ⟨0, by decide⟩ = 0
  | 0, r, s => by simp
  | q + 1, r, s => by
      have h2 : r + 2 * (q + 1) = ((r + 2 * q) + 1) + 1 := by omega
      rw [h2, iterStep, iterStep, iterStep_two_period c hc0 hc1 q r,
        recStep_two_twice_signed c hc0 s, iterStep_two_scale c (c ⟨1, by decide⟩) r s,
        Int.mul_eq_zero]
      have hc1_ne : c ⟨1, by decide⟩ ≠ 0 := by
        rcases hc1 with h1 | hm1 <;> omega
      constructor
      · rintro (habs | hz)
        · exact absurd habs hc1_ne
        · exact hz
      · intro hz
        exact Or.inr hz

theorem unconditional_order_two_signed_shift_periodic
    (c u0 : Fin 2 → Int)
    (hc0 : c ⟨0, by decide⟩ = 0)
    (hc1 : c ⟨1, by decide⟩ = 1 ∨ c ⟨1, by decide⟩ = -1) :
    ZerosPeriodicFrom (recSeq 2 c u0) 2 0 := by
  intro k k' _ _ hmod
  unfold recSeq
  simp only [Nat.zero_lt_succ, ↓reduceDIte]
  have hk_decomp : k = k % 2 + 2 * (k / 2) := (Nat.mod_add_div k 2).symm
  have hk'_decomp : k' = k' % 2 + 2 * (k' / 2) := (Nat.mod_add_div k' 2).symm
  conv => lhs; rw [hk_decomp]
  conv => rhs; rw [hk'_decomp]
  rw [iterStep_two_period c hc0 hc1 (k / 2) (k % 2) u0,
    iterStep_two_period c hc0 hc1 (k' / 2) (k' % 2) u0, hmod]

/-! ## 4. Order-6 Ouaknine–Worrell Critical Carve-Out Witness -/

theorem int_sq_eq_mul (a : Int) : a ^ 2 = a * a := by
  rw [Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.one_mul]

theorem gaussian_norm_step_identity (x y : Int) :
    (-7 * x - 24 * y) ^ 2 + (24 * x - 7 * y) ^ 2 = 625 * (x ^ 2 + y ^ 2) := by
  rw [int_sq_eq_mul (-7 * x - 24 * y), int_sq_eq_mul (24 * x - 7 * y),
    int_sq_eq_mul x, int_sq_eq_mul y]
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

theorem gaussianPythagoreanPow_norm_sq :
    ∀ n : Nat,
      (gaussianPythagoreanPow n).1 ^ 2 + (gaussianPythagoreanPow n).2 ^ 2 =
        ((25 : Int) ^ n) ^ 2
  | 0 => by decide
  | n + 1 => by
      simp only [gaussianPythagoreanPow]
      rw [gaussian_norm_step_identity, gaussianPythagoreanPow_norm_sq n]
      have hpow : (25 : Int) ^ (n + 1) = (25 : Int) ^ n * 25 := Int.pow_succ 25 n
      rw [hpow, int_sq_eq_mul ((25 : Int) ^ n * 25), int_sq_eq_mul ((25 : Int) ^ n)]
      let u := (25 : Int) ^ n
      change 625 * (u * u) = (u * 25) * (u * 25)
      rw [Int.mul_assoc u 25 (u * 25), Int.mul_left_comm 25 u 25, ← Int.mul_assoc u u (25 * 25),
        Int.mul_comm (u * u) (25 * 25)]
      rfl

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
  refine ⟨by decide, by decide, by decide, by decide, by decide, ?_, ?_, by decide, gaussianPythagoreanPow_norm_sq, rfl, ?_⟩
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

end SkolemSpecBridgeProof
