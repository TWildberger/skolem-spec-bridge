# `skolem-spec-bridge` — Specification-Boundary Audit & Six-Checker Lean 4.36.0 Transport Package for `alpoge-lean-statements`

Self-contained specification audit, exact-integer witness evaluator, and zero-external-dependency (`Init`-only) Lean `v4.36.0` package accompanying our technical review of Levent Alpöge's December 2026 `SkolemProblem.lean`, `SkolemPositivity.lean`, and the 41-file `alpoge-lean-statements` specification corpus (`Mathlib` commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`).

## Scope & Claim Discipline

This repository separates **six-checker Lean `v4.36.0` theorem certificates** from **exact big-integer Python computations** and **mathematical scope observations**:

1. **Lean `v4.36.0` Six-Checker Package (`lean_skolem_bridge/`, `0` `sorry`, `0` `native_decide`, `0` imports of `statement := sorry`):**
   Verified via `lake build`, `lake env leanchecker --fresh Solution`, and `lake comparator --config comparator.json --paranoid` across all six checkers bundled with `leanprover/lean4:v4.36.0`:
   - `Lean default C++ kernel` (accepted)
   - `leanchecker-paranoid` (accepted)
   - `lean4lean` (`1,927` declarations checked, accepted)
   - `nanoda_bin` (accepted)
   - `con-leche` (`1,926` declarations accepted `--verified`; `Lean.Syntax` is modelled as 1 in-process inductive block rather than a file record, accounting for the `1,927` vs. `1,926` count)
   - `con-ron` (`1,926` declarations accepted `--verified`; same 1 in-process `Lean.Syntax` block)

   | Exported Theorem (`SkolemSpecBridge.*`) | Exact Hypotheses & Guarantee | `#print axioms` Footprint |
   | :--- | :--- | :--- |
   | `listRecurrence_reverse_eq_recSeqList` | For all `c init : List Int` with **`init.length = c.length`** and all `k : Nat`, `listRecurrence c.reverse init k = recSeqList c init k` (transports valid equal-length recurrence inputs across opposite coefficient orderings). | `[propext, Quot.sound]` |
   | `skolem_periodic_implies_canonical_resolution` | Conditional implication: given `(P, B)` satisfying `SkolemZerosPeriodic P B`, proves `SkolemBound (fun N M => B N M + P N)`, total Boolean decider `decideHasZero P B`, and `canonicalZeroSet P B` with strictly positive periods (`0 < prog.2`) and disjoint sporadic/periodic support. (`Classical.choice` enters transitively via `Init.Classical` in `List.any_eq_true` / `omega`.) | `[propext, Classical.choice, Quot.sound]` |
   | `unconditional_order_le_one_periodic` | Unconditional `ZerosPeriodicFrom (recSeq N c u0) 1 0` for all integer linear recurrences of order `N ≤ 1`. | `[propext, Quot.sound]` |
   | `unconditional_order_two_signed_shift_periodic` | Unconditional `ZerosPeriodicFrom (recSeq 2 c u0) 2 0` for all order-2 recurrences `u_{k+2} = ± u_k`. | `[propext, Quot.sound]` |
   | `order6_pythagorean_critical_witness_audit` | Certifies `length = 6 > 5`, `a_0 ≠ 0`, exact agreement between `listRecurrence` and Gaussian-Pythagorean closed forms across `n = 0 .. 12` for both `B_0 = 24` (including `u_8 = 52969170756096`) and `B_0 = 1`, `|(-7+24i)^n|^2 = 25^(2n)` for all `n : Nat`, and `24 < 7 * (25 * L)` / `1 < 7 * (25 * L)` for all `L ≥ 1`. (`Classical.choice` enters transitively via `omega`.) | `[propext, Classical.choice, Quot.sound]` |

2. **Paired Order-6 Integer Recurrence Outside `SkolemPositivity.IsTameClass` (`src/alpoge_41_spec_auditor.py`):**
   - Characteristic polynomial $P(X) = (X - 25)^2 (X^2 + 14X + 625)^2$, `a = [-244140625, 8593750, -419375, 37300, -671, 22]`, $u_n^{(B_0)} = 25^n [25 n (1 - \operatorname{Re}(w^n)) + B_0 \operatorname{Im}(w^n)]$ with $w = (-7 + 24i)/25 = ((3+4i)/5)^2$.
   - On residue class `r = 0` (`L = skolemPeriod 6 > 0`), both variants have `dominantCount = 6`, `IsCriticalClass 7` (`0 < B_0 < 7 · 25 L`), `¬ IsOscillatingClass`, and `¬ IsStableClass` (fixing `x = max(X, 0)` first, then using unit-circle density of `w^{Lm}`). Thus **neither satisfies `ClassesSatisfy IsTameClass`**, placing both outside the stated hypothesis of `PositivityTame`:
     - **Variant B (`B_0 = 1`, `init = [0, 824, 57264, 280104, 22933344, 2428840984]`):** Certified strictly positive across `n = 1 .. 10,000` by our **exact big-integer Python scan** (zero floating-point rounding; minimum ratio on `1 .. 10,000` at `n = 1,345`, $u_{1345}^{(1)} / 25^{1345} \approx +0.00268571$). Global non-negativity reduces via the half-angle identity to whether $0 < -\tan(\phi_n / 2) < 1 / (25 n)$ ever holds for $\phi_n = \arg(w^n) \in (-\pi, \pi)$—an unsettled one-sided Diophantine approximation property of $\arg(w)/(2\pi)$ (the finite scan is numerics, not a proof of global positivity or undecidability).
     - **Variant A (`B_0 = 24`, `init = [0, 1376, 49536, 43296, 31078656, 2462811616]`):** Certified by exact big-integer scan to stay strictly positive for `1,344` steps (with kernel-verified $u_8 = +52{,}969{,}170{,}756{,}096$) before turning negative at `n = 1,345` ($u_{1345}^{(24)} / 25^{1345} \approx -0.007216$)—a decided non-positive instance illustrating long positive prefixes inside the critical cone.

3. **Two-Sided `SzpiroConjecture.OverRationals` Validation Target:**
   - `conductorExponent E := sInf (oggValues E)` applies Ogg–Saito's formula $f + m_p = v_p(\Delta) + 1$ (which includes wild ramification on a minimal model, unlike `logTameCond` on line 61). Identifying `sInf (oggValues E)` with the textbook conductor exponent $f_{\text{true}}(E)$ requires **`IsLeast (oggValues E) (f_true E)`** (both existence of an encoded `IsTateForm` model at every prime including $p = 2, 3$ and absence of spuriously smaller exponents from non-minimal/misclassified models).

## Reproduction

```bash
# 1. Run standalone unit tests (Order-6 exact big-int scan, reversal, tower metrics & Lean hygiene)
python3 -m unittest discover -s tests -v

# 2. (Optional) Fetch upstream 41 statement files from nielsr/alpoge-lean-statements & re-run full scan
bash scripts/fetch_statements.sh
python3 src/alpoge_41_spec_auditor.py

# 3. Verify SkolemSpecBridge across all 6 bundled Lean 4.36.0 checkers
python3 scripts/replay_alpoge_project03_6kernel.py \
  --target local-bridge \
  --write-json results/skolem_bridge_6kernel_verification.json
```

## License

All original code, Lean `v4.36.0` specification-bridge modules (`lean_skolem_bridge/`), exact-integer scripts, and documentation in this repository are released under the [MIT License](LICENSE). Upstream statement files fetched by `scripts/fetch_statements.sh` remain under the authorship and terms of Levent Alpöge (`statements_only.tar.gz`).
