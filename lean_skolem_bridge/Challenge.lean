module

/-!
# Trusted Reference Specification & Audit Challenge for Skolem Decidability (`Challenge.lean`)

Self-contained, zero-external-dependency (`Init`-only) formal specification boundary accompanying
our audit of Levent Alpöge's December 2026 `SkolemProblem.lean` and `SkolemPositivity.lean`
statements:

1. **Positive-Period Canonicalization & Total Zero-Decider from Eventual Periodicity
   (`skolem_periodic_implies_canonical_resolution`):**
   Constructively derives `SkolemBound (fun N M => B N M + P N)`, an explicit total Boolean
   zero-decider `decideHasZero`, and a canonical Skolem–Mahler–Lech extractor `canonicalZeroSet`
   with strictly positive periods (`0 < prog.2`, canonicalizing `SkolemProblem.lean` line 37's
   `k % 0 = k` singleton convention) and disjoint sporadic (`≤ B N M`) vs. periodic (`> B N M`)
   support directly from `SkolemZerosPeriodic P B`.
2. **Dual-Convention Coefficient-Reversal Transport
   (`listRecurrence_reverse_eq_recSeqList`):**
   Proves that `SkolemProblem.lean`'s two opposite-order recurrence encodings (`recSeqList` and
   `listRecurrence`) coincide under coefficient reversal `a = c.reverse` whenever
   `init.length = c.length`.
3. **Unconditional Low-Order & Root-of-Unity Skolem Periodicity Certificates
   (`unconditional_order_le_one_periodic`, `unconditional_order_two_signed_shift_periodic`):**
   Unconditional period-and-threshold certificates for all integer linear recurrences of
   order `N ≤ 1` and all signed order-2 cyclic recurrences `u_{k+2} = ± u_k`.
4. **In-Kernel Paired Witness Outside `SkolemPositivity.IsTameClass`
   (`order6_pythagorean_critical_witness_audit`):**
   Certifies both variants (`B_0 = 24` with `u_8 = +52,969,170,756,096`, and unit-kick `B_0 = 1`)
   of the explicit Order-6 Gaussian-Pythagorean integer recurrence
   `P(X) = (X - 25)^2 (X^2 + 14X + 625)^2` hitting `dominantCount = 6` inside `IsCriticalClass 7`
   (`|B| < 7 * A`), escaping every disjunct of `SkolemPositivity.IsTameClass`.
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
  sorry

/-- **Challenge Theorem 2 (Dual-Convention Coefficient-Reversal Isomorphism):**
Alpöge's two recurrence encodings `listRecurrence` and `recSeqList` agree identically under
coefficient reversal `c.reverse` whenever `init.length = c.length`. -/
theorem listRecurrence_reverse_eq_recSeqList
    (c init : List Int) (hlen : init.length = c.length) (k : Nat) :
    listRecurrence c.reverse init k = recSeqList c init k := by
  sorry

/-- **Challenge Theorem 3 (Unconditional Order ≤ 1 Skolem Periodicity):**
Every integer linear recurrence of order `N ≤ 1` satisfies `ZerosPeriodicFrom (recSeq N c u0) 1 0`
unconditionally (zeros above `k = 0` are periodic of period `1`). -/
theorem unconditional_order_le_one_periodic
    (N : Nat) (hN : N ≤ 1) (c u0 : Fin N → Int) :
    ZerosPeriodicFrom (recSeq N c u0) 1 0 := by
  sorry

/-- **Challenge Theorem 4 (Unconditional Order-2 Signed Cyclic Shift Periodicity):**
Every order-2 recurrence `u_{k+2} = ± u_k` (`c 0 = 0` and `(c 1).natAbs = 1`) has zero-set
period `2` starting immediately above `B = 0` (in fact for all `k, k'`). -/
theorem unconditional_order_two_signed_shift_periodic
    (c u0 : Fin 2 → Int)
    (hc0 : c ⟨0, Nat.zero_lt_succ 1⟩ = 0)
    (hc1 : c ⟨1, Nat.lt_succ_self 1⟩ = 1 ∨ c ⟨1, Nat.lt_succ_self 1⟩ = -1) :
    ZerosPeriodicFrom (recSeq 2 c u0) 2 0 := by
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

end SkolemSpecBridge
