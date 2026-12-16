# `skolem-spec-bridge` — Specification-Boundary Audit, Six-Checker `69`-Digit Sign Certificate & Mathlib Exclusion Proof for `alpoge-lean-statements`

Self-contained specification audit, exact-integer & certified continued-fraction witness evaluator, zero-external-dependency (`Init`-only) six-checker Lean `v4.36.0` package (`lean_skolem_bridge/`), and standalone Mathlib `v4.36.0` formal non-implication module (`mathlib_proofs/Order6NotTameClass.lean`) accompanying our technical review of Levent Alpöge's December 2026 `SkolemProblem.lean`, `SkolemPositivity.lean`, and the 41-file `alpoge-lean-statements` specification corpus (`Mathlib` commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`).

## Scope & Claim Discipline

This repository separates **six-checker `Init`-only Lean `v4.36.0` theorem certificates**, **zero-`sorry` Mathlib `v4.36.0` complex-analytic exclusion proofs**, **certified high-precision continued-fraction / exact big-integer Python computations**, and **open Diophantine questions**:

1. **Lean `v4.36.0` Six-Checker Package (`lean_skolem_bridge/`, `0` `sorry`, `0` `native_decide`, `0` imports of `statement := sorry`):**
   Verified via `lake build`, `lake env leanchecker --fresh Solution`, and `lake comparator --config comparator.json --paranoid` across all six checkers bundled with `leanprover/lean4:v4.36.0`:
   - `Lean default C++ kernel` (accepted)
   - `leanchecker-paranoid` (accepted)
   - `lean4lean` (`3,376` declarations checked, accepted)
   - `nanoda_bin` (accepted)
   - `con-leche` (`3,375` declarations accepted `--verified`; `Lean.Syntax` is modelled as 1 in-process inductive block rather than a file record, accounting for the `3,376` vs. `3,375` count)
   - `con-ron` (`3,375` declarations accepted `--verified`; same 1 in-process `Lean.Syntax` block)

   | Exported Theorem (`SkolemSpecBridge.*`) | Exact Hypotheses & Guarantee | `#print axioms` Footprint |
   | :--- | :--- | :--- |
   | `listRecurrence_reverse_eq_recSeqList` | For all `c init : List Int` with **`init.length = c.length`** and all `k : Nat`, `listRecurrence c.reverse init k = recSeqList c init k` (transports valid equal-length recurrence inputs across opposite coefficient orderings). | `[propext, Quot.sound]` |
   | `skolem_periodic_implies_canonical_resolution` | Conditional implication: given `(P, B)` satisfying `SkolemZerosPeriodic P B`, proves `SkolemBound (fun N M => B N M + P N)`, total Boolean decider `decideHasZero P B`, and `canonicalZeroSet P B` with strictly positive periods (`0 < prog.2`) and disjoint sporadic/periodic support. (`Classical.choice` enters transitively via `Init.Classical` in `List.any_eq_true` / `omega`.) | `[propext, Classical.choice, Quot.sound]` |
   | `unconditional_order_le_one_periodic` | Unconditional `ZerosPeriodicFrom (recSeq N c u0) 1 0` for all integer linear recurrences of order `N ≤ 1`. | `[propext, Quot.sound]` |
   | `unconditional_order_two_signed_shift_periodic` | Unconditional `ZerosPeriodicFrom (recSeq 2 c u0) 2 0` for all order-2 recurrences `u_{k+2} = ± u_k`. | `[propext, Quot.sound]` |
   | `order6_pythagorean_critical_witness_audit` | Certifies `length = 6 > 5`, `a_0 ≠ 0`, exact agreement between `listRecurrence` and Gaussian-Pythagorean closed forms across `n = 0 .. 12` for both `B_0 = 24` (including `u_8 = 52969170756096`) and `B_0 = 1`, `|(-7+24i)^n|^2 = 25^(2n)` for all `n : Nat`, and `24 < 7 * (25 * L)` / `1 < 7 * (25 * L)` for all `L ≥ 1`. | `[propext, Classical.choice, Quot.sound]` |
   | **`order6_unit_kick_negative_at_69_digit_convergent`** | Proves `(∀ n : Nat, listRecurrence order6PythagoreanCoeffs order6UnitKickInit n = order6UnitKickClosedForm n)` **for all `n : Nat`** AND **`listRecurrence order6PythagoreanCoeffs order6UnitKickInit order6UnitKickFirstNegIndex < 0`** at the exact `69`-digit 149th convergent denominator `n* = q_149 = 927749601576164113377579318566021038628282292796874793041785596155201` via `23 × 10`-bit checkpointed `1024`-bit dyadic complex-ball binary exponentiation (`0` `native_decide`). | `[propext, Classical.choice, Quot.sound]` |

2. **Zero-`sorry` Mathlib `v4.36.0` Formal Non-Implication Module (`mathlib_proofs/Order6NotTameClass.lean`):**
   - Proves directly against the verbatim definitions of `SkolemPositivity.lean` (`Mathlib` rev `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, `#print axioms`: `[propext, Classical.choice, Quot.sound]`):
     ```lean
     theorem exists_order6_recList_not_classesSatisfy_isTameClass :
         ∃ a init : List ℤ,
           IsRecList a init ∧
           a.length = 6 ∧
           ¬ ClassesSatisfy (fun _ β Q => IsTameClass β Q) a.length (listRecurrence a init)
     ```
   - Uses an elementary unit-circle Dirichlet pigeonhole proof (`exists_close_power_unit_circle` + `bracket_neg_of_fourth_quadrant`, zero trigonometry imports) together with a mod-5 invariant (`(gPow n).1 % 5 = 3 ∧ (gPow n).2 % 5 = 4` for all `n ≥ 1`) certifying that $w = (-7+24i)/25$ has infinite multiplicative order.

3. **Order-6 Recurrence Family Outside `SkolemPositivity.IsTameClass`: Universal `Positivity` Resolved at `69` Digits vs. Open `UltimatePositivity` (`src/alpoge_41_spec_auditor.py`):**
   - Characteristic polynomial $P(X) = (X - 25)^2 (X^2 + 14X + 625)^2$, `a = [-244140625, 8593750, -419375, 37300, -671, 22]`, with $w = (-7 + 24i)/25 = ((3+4i)/5)^2$ and normalized rotation angle $\alpha = \frac{\arg(w)}{2\pi} = \frac{1}{4} + \frac{\arctan(1/7)}{\pi}$.
   - **Variant B (`B_0 = 1`, `init = [0, 824, 57264, 280104, 22933344, 2428840984]`):**
     - **Universal `Positivity` (`∀ m, 0 ≤ u_m`) — Refuted & Certified in 6 Kernels at `69` Digits:** For $n \ge 1$, $u_n^{(1)} \le 0$ implies $0 < \frac{p}{n} - \alpha < \frac{1}{25\pi n^2} < \frac{1}{2n^2}$. By **Legendre's Theorem**, *every* non-positive index $n \ge 1$ must be an odd continued-fraction convergent denominator $q_{2m+1}$ of $\alpha = \frac{1}{4} + \frac{\arctan(1/7)}{\pi}$. High-precision (`1,200`-digit) continued-fraction evaluation shows $u_n^{(1)} > 0$ for **every** $1 \le n < q_{149}$, and its exact **first negative term** occurs at the `69`-digit 149th convergent ($a_{150} = 99 > 25\pi \approx 78.54$):
       $$n^* = q_{149} = 927749601576164113377579318566021038628282292796874793041785596155201, \qquad \frac{u_{n^*}^{(1)}}{25^{n^*}} \approx -1.4466506477 \times 10^{-71} < 0,$$
       machine-checked across all 6 Lean `v4.36.0` kernels in `order6_unit_kick_negative_at_69_digit_convergent`.
     - **`UltimatePositivity` (`∀ᶠ m in Filter.atTop, 0 ≤ u_m`, second conjunct of `PositivityTame`) — Exact Open Diophantine Reduction:** `Variant B` is *ultimately non-negative* if and only if $\alpha = \frac{1}{4} + \frac{\arctan(1/7)}{\pi}$ has only finitely many odd convergents satisfying $q_{2m+1}(p_{2m+1} - q_{2m+1}\alpha) < \frac{1}{25\pi} + O(q_{2m+1}^{-2})$ (empirically 7 such odd convergents occur below $10^{504}$, including $a_{498} = 353$ at `242` digits; whether the partial quotients of $\arctan(1/7)/\pi$ are bounded or exceed $25\pi$ infinitely often is open).
   - **Variant A (`B_0 = 24`, `init = [0, 1376, 49536, 43296, 31078656, 2462811616]`):** Stays strictly positive for `1,344` steps (kernel-verified $u_8 = +52{,}969{,}170{,}756{,}096$) before turning negative at `n = 1,345` ($q_5 = 1345$).
   - **Variant C (Inhomogeneous Split-Prime Shift, `init = [2988, 17504, 3449844, 108937084, 7039724, 118193126764]`):** Same Order-6 characteristic polynomial with target phase $z_0 = \frac{5+12i}{13} = \frac{(3+2i)^2}{13}$ ($\beta_0 = \frac{1}{4} - \frac{\arctan(1/5)}{\pi}$, prime $13 \perp 5$ in $\mathbb{Z}[i]$), $A_0 = 25, B_0 = 1, C_0 = 25$, breaking Legendre's homogeneous convergent shortcut (`Descombes` inhomogeneous hits at `8`, `250`, `280`, and `297` digits, separated by a `242`-order-of-magnitude positive desert).

4. **Two-Sided `SzpiroConjecture.OverRationals` Validation Target:**
   - `conductorExponent E := sInf (oggValues E)` applies Ogg–Saito's formula $f + m_p = v_p(\Delta) + 1$. Identifying `sInf (oggValues E)` with the textbook conductor exponent $f_{\text{true}}(E)$ requires **`IsLeast (oggValues E) (f_true E)`** (both existence of an encoded `IsTateForm` model at every prime including $p = 2, 3$ and absence of spuriously smaller exponents from non-minimal/misclassified models).

## Reproduction

```bash
# 1. Run standalone unit tests (Order-6 big-int + 69-digit CF witness, reversal, tower metrics & Lean hygiene)
python3 -m unittest discover -s tests -v

# 2. (Optional) Fetch upstream 41 statement files from nielsr/alpoge-lean-statements & re-run full scan
bash scripts/fetch_statements.sh
python3 src/alpoge_41_spec_auditor.py

# 3. Verify SkolemSpecBridge (including 69-digit Challenge Theorem 6) across all 6 bundled Lean 4.36.0 checkers
python3 scripts/replay_alpoge_project03_6kernel.py \
  --target local-bridge \
  --write-json results/skolem_bridge_6kernel_verification.json

# 4. (Optional, inside any Lean v4.36.0 + Mathlib fc4f59e5 environment) Verify Order6NotTameClass.lean
lake env lean mathlib_proofs/Order6NotTameClass.lean
```

## License

All original code, Lean `v4.36.0` specification-bridge modules (`lean_skolem_bridge/` and `mathlib_proofs/`), exact-integer scripts, and documentation in this repository are released under the [MIT License](LICENSE). Upstream statement files fetched by `scripts/fetch_statements.sh` remain under the authorship and terms of Levent Alpöge (`statements_only.tar.gz`).
