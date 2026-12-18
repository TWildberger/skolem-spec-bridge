module

public import Solution
public meta import Lean.Elab.Command
public meta import Lean.Util.CollectAxioms

/-!
# Compile-Time Transitive Axiom & Byte-Prefix Template Audit (`Audit.lean`)

Verifies at elaboration time that:
1. All six exported challenge theorems (plus the minimal-order-6 Hankel certificate) in `Solution.lean`
   depend solely on standard foundational axioms inside `{propext, Classical.choice, Quot.sound}` —
   with **zero `sorryAx`**, **zero `Lean.ofReduceBool` (`native_decide`)**, and **zero `Classical.choice`**
   on the constructive periodicity-to-canonical-decider bridge!
2. `Challenge.lean` and `Solution.lean` share a byte-identical declaration block for every
   specification definition up to the first theorem proof body.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

open Lean Elab Command

run_cmd do
  let targets : List Name := [
    ``SkolemSpecBridge.skolem_periodic_implies_canonical_resolution,
    ``SkolemSpecBridge.listRecurrence_reverse_eq_recSeqList,
    ``SkolemSpecBridge.unconditional_order_le_one_periodic,
    ``SkolemSpecBridge.unconditional_order_two_signed_shift_periodic,
    ``SkolemSpecBridge.order6_pythagorean_critical_witness_audit,
    ``SkolemSpecBridge.order6_unit_kick_negative_at_69_digit_convergent,
    ``SkolemSpecBridge.order6_unit_kick_first_negative_minimality_and_composite_multiple,
    ``SkolemSpecBridge.order6_variant_c_first_and_second_negative_indices,
    ``SkolemSpecBridge.order6_unit_kick_hankel_det_mod7_eq_six,
    ``SkolemSpecBridge.order6_variant_c_hankel_det_mod11_nonzero
  ]
  let choiceFreeTargets : List Name := [
    ``SkolemSpecBridge.skolem_periodic_implies_canonical_resolution,
    ``SkolemSpecBridge.listRecurrence_reverse_eq_recSeqList,
    ``SkolemSpecBridge.unconditional_order_le_one_periodic,
    ``SkolemSpecBridge.unconditional_order_two_signed_shift_periodic
  ]
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for thm in targets do
    let axioms ← collectAxioms thm
    for ax in axioms do
      if ax ∉ allowed then
        throwError m!"Disallowed axiom in {thm}: {ax}"
    if thm ∈ choiceFreeTargets && axioms.contains ``Classical.choice then
      throwError m!"Constructive theorem {thm} unexpectedly depends on Classical.choice!"
  let thisFile : System.FilePath := ⟨← getFileName⟩
  let baseDir : System.FilePath := thisFile.parent.getD ⟨"."⟩
  let chalSrc ← IO.FS.readFile (baseDir / "Challenge.lean")
  let solSrc ← IO.FS.readFile (baseDir / "Solution.lean")
  let marker := "theorem skolem_periodic_implies_canonical_resolution"
  let chalTail := (chalSrc.splitOn "namespace SkolemSpecBridge").drop 1
  let solTail := (solSrc.splitOn "namespace SkolemSpecBridge").drop 1
  match chalTail, solTail with
  | [cBody], [sBody] =>
    match cBody.splitOn marker with
    | prefixPart :: _ =>
      if !(sBody.startsWith (prefixPart ++ marker)) then
        throwError "Solution.lean declaration block diverges from frozen Challenge.lean prefix!"
    | [] => throwError "Marker missing in Challenge.lean"
  | _, _ => throwError "Expected single `namespace SkolemSpecBridge` block in Challenge.lean and Solution.lean"

#print axioms SkolemSpecBridge.skolem_periodic_implies_canonical_resolution
#print axioms SkolemSpecBridge.listRecurrence_reverse_eq_recSeqList
#print axioms SkolemSpecBridge.unconditional_order_le_one_periodic
#print axioms SkolemSpecBridge.unconditional_order_two_signed_shift_periodic
#print axioms SkolemSpecBridge.order6_pythagorean_critical_witness_audit
#print axioms SkolemSpecBridge.order6_unit_kick_negative_at_69_digit_convergent
#print axioms SkolemSpecBridge.order6_unit_kick_first_negative_minimality_and_composite_multiple
#print axioms SkolemSpecBridge.order6_variant_c_first_and_second_negative_indices
#print axioms SkolemSpecBridge.order6_unit_kick_hankel_det_mod7_eq_six
#print axioms SkolemSpecBridge.order6_variant_c_hankel_det_mod11_nonzero
