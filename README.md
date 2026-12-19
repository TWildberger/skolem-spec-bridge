# `skolem-spec-bridge` — Specification-Boundary Audit, Six-Checker `69`-Digit Minimality & `Variant C` Certificates, and Mathlib Exact Threshold Reduction for `alpoge-lean-statements`

Self-contained specification audit, exact-integer & certified continued-fraction witness evaluator, unified 4-algorithm Critical LRS & Li–Cayley GRH solver (`src/critical_lrs_solver.py`), zero-external-dependency (`Init`-only) six-checker Lean `v4.36.0` package (`lean_skolem_bridge/`), standalone Mathlib `v4.36.0` formal modules (`mathlib_proofs/Order6NotTameClass.lean`, `mathlib_proofs/Order6ExactThresholdEquivalence.lean`, `mathlib_proofs/Order6CriticalThresholdPi.lean`, and `mathlib_proofs/LiCayleyGrhPositivityBridge.lean`), and `google-deepmind/formal-conjectures` benchmark packet (`formal_conjectures/`) accompanying our technical review of Levent Alpöge's December 2026 `SkolemProblem.lean`, `SkolemPositivity.lean`, and the 41-file `alpoge-lean-statements` specification corpus (`Mathlib` commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`).

## Scope & Claim Discipline

> **Mandatory Scope Boundary (`Variant B` / `Variant C` vs. `PositivityTame` & `UltimatePositivity`):**
> The Order-6 Gaussian-Pythagorean integer recurrences **`Variant B`** (`B_0 = 1`, `init = [0, 824, 57264, 280104, 22933344, 2428840984]`) and **`Variant C`** (`z_0 = (5+12i)/13`, `init = [188, 3804, 1114044, 26598684, 321724, 23747587164]`) with characteristic polynomial `P(X) = (X - 25)^2 (X^2 + 14X + 625)^2` are certified **scope-boundary counterexamples outside `SkolemPositivity.IsTameClass`** — **not** a refutation of the conditional `PositivityTame` theorem inside `IsTameClass` and **not** a resolution of open `UltimatePositivity`.

This repository strictly separates **six-checker `Init`-only Lean `v4.36.0` theorem certificates**, **zero-`sorry` Mathlib `v4.36.0` exclusion & exact-threshold equivalence proofs**, **certified high-precision continued-fraction Python computations**, and **open Diophantine questions**:

| Claim Row | Artifact & Identifier | Axiom / Hygiene Footprint | Verification Boundary |
| :--- | :--- | :--- | :--- |
| **(i) Negativity at `69`-digit $n^* = q_{149}$** (`listRecurrence a init_B q_149 < 0`, plus all-`n` closed form) | `lean_skolem_bridge/Solution.lean`: `SkolemSpecBridge.order6_unit_kick_negative_at_69_digit_convergent` | `[propext, Classical.choice, Quot.sound]`; `0` `sorry`, `0` `native_decide` | **All 6 `leanprover/lean4:v4.36.0` checkers** (`Lean default`, `leanchecker-paranoid`, `lean4lean`, `nanoda_bin`, `con-leche`, `con-ron`; `results/skolem_bridge_6kernel_verification.json`) |
| **(ii) Exact `69`-digit first-negative minimality ($1 \le n < q_{149} \implies u_n^{(1)} > 0$, $u_0^{(1)} = 0$) & negativity at `242`-digit composite multiple $2 q_{497}$** | `lean_skolem_bridge/Solution.lean` (`MinimalityAlgebra.lean` + `MinimalityData.lean`): `SkolemSpecBridge.order6_unit_kick_first_negative_minimality_and_composite_multiple` | `[propext, Classical.choice, Quot.sound]`; `0` `sorry`, `0` `native_decide` | **All 6 `leanprover/lean4:v4.36.0` checkers** (`4,708` declarations checked end-to-end in pure `Init` via Stern–Brocot unit-circle invariants across `[a_3, ..., a_{148}]` and `2800`-bit conjugate-ball identity) |
| **(iii) Inhomogeneous `Variant C` ($u_0 = 188 > 0$) all-`n` closed form & exact 1st (`27,513,881`) and 2nd (`1,563,788,298,087`) negative indices** | `lean_skolem_bridge/Solution.lean`: `SkolemSpecBridge.order6_variant_c_first_and_second_negative_indices` (plus `order6_variant_c_hankel_det_mod11_nonzero`) | `[propext, Classical.choice, Quot.sound]`; `0` `sorry`, `0` `native_decide` | **All 6 `leanprover/lean4:v4.36.0` checkers** (pure-`Init` rotated unit-circle anchored-block covering across `1.56 × 10^12` steps in 7 blocks) |
| **(iv) Exclusion from `SkolemPositivity.IsTameClass`** (`¬ ClassesSatisfy (fun _ β Q => IsTameClass β Q) 6 u`) | `mathlib_proofs/Order6NotTameClass.lean`: `Order6PositivityBoundary.exists_order6_recList_not_classesSatisfy_isTameClass` | `[propext, Classical.choice, Quot.sound]`; `0` `sorry`, `0` `native_decide` | **Lean `v4.36.0` default kernel against stock `Mathlib`** rev `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` |
| **(v) Exact `arctan` sign characterization, strict separation $\tau(q) > 25\pi$, quadratic finite-fiber lemma & two-way `UltimatePositivity` reduction** | `mathlib_proofs/Order6ExactThresholdEquivalence.lean`: `Order6ExactThreshold.ultimatePositivity_iff_coprime_exceedance_finite` (plus Theorems 1–3) | `[propext, Classical.choice, Quot.sound]`; `0` `sorry`, `0` `native_decide` | **Lean `v4.36.0` default kernel against stock `Mathlib`** rev `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (paired with `4,650`-digit witness check of $q_{3241}$ in `results/ouaknine_exact_threshold_witnesses.json`) |
| **(vi) Baker-free two-sided directed-margin theorem & $\pi A < |B| \implies \neg\texttt{UltimatePositivity}$ with arbitrary $o(1/n)$ subdominant tails** | `mathlib_proofs/Order6CriticalThresholdPi.lean`: `Order6CriticalThresholdPi.not_eventually_nonneg_of_gt_pi_mul_with_subdominant_tail` (plus `exists_unbounded_two_sided_directed_hits` & `not_eventually_nonneg_of_pure_critical_gt_pi`) | `[propext, Classical.choice, Quot.sound]`; `0` `sorry`, `0` `native_decide` | **Lean `v4.36.0` default kernel against stock `Mathlib`** rev `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (closes the $(\pi, 7)$ gap below `IsCriticalClass 7` for non-torsion $l$ and $o(R^n/n)$ subdominant tails) |
| **(vii) `google-deepmind/formal-conjectures` single-question benchmark packet** | `formal_conjectures/Order6GaussianPythagoreanPositivity.lean` & `formal_conjectures/PR_SUBMISSION_GUIDE.md` | `[propext, Classical.choice, Quot.sound]`; `0` `sorry`, `0` `native_decide` on companion | **Lean `v4.36.0` default kernel against stock `Mathlib`** + ready-to-file `FormalConjectures.Util.ProblemImports` (`@[category research open, AMS 11]`) PR module |
| **(viii) Li–Cayley `UltimatePositivity` ↔ Cross-Lab Dirichlet `GRH` bridge & complex `L(s, χ)` conjugation symmetry** | `mathlib_proofs/LiCayleyGrhPositivityBridge.lean`: `LiCayleyGrhPositivityBridge.completedLFunctionGRH_iff_multiset_ultimatePositivity` (plus `LFunction_inv_conj` & `multiset_liPositivity_iff_all_re_eq_half`) | `[propext, Classical.choice, Quot.sound]`; `0` `sorry`, `0` `native_decide` | **Lean `v4.36.0` default kernel against stock `Mathlib`** rev `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (paired with 4-algorithm solver `src/critical_lrs_solver.py`) |

1. **Lean `v4.36.0` Six-Checker Package (`lean_skolem_bridge/`, `0` `sorry`, `0` `native_decide`, `0` imports of `statement := sorry`):**
   Verified via `lake build`, `lake env leanchecker --fresh Solution`, and `lake comparator --config comparator.json --paranoid` across all six checkers bundled with `leanprover/lean4:v4.36.0`:
   - `Lean default C++ kernel` (accepted)
   - `leanchecker-paranoid` (accepted)
   - `lean4lean` (`4,708` declarations checked, accepted)
   - `nanoda_bin` (accepted)
   - `con-leche` (`4,707` declarations accepted `--verified`; `Lean.Syntax` is modelled as 1 in-process inductive block rather than a file record)
   - `con-ron` (`4,707` declarations accepted `--verified`; same 1 in-process `Lean.Syntax` block)

   | Exported Theorem (`SkolemSpecBridge.*`) | Exact Hypotheses & Guarantee | `#print axioms` Footprint |
   | :--- | :--- | :--- |
   | `listRecurrence_reverse_eq_recSeqList` | For all `c init : List Int` with **`init.length = c.length`** and all `k : Nat`, `listRecurrence c.reverse init k = recSeqList c init k`. | `[propext, Quot.sound]` |
   | `skolem_periodic_implies_canonical_resolution` | Conditional implication: given `(P, B)` satisfying `SkolemZerosPeriodic P B`, proves `SkolemBound (fun N M => B N M + P N)`, total Boolean decider `decideHasZero P B`, and `canonicalZeroSet P B` with strictly positive periods (`0 < prog.2`) and disjoint sporadic/periodic support. | `[propext, Quot.sound]` |
   | `unconditional_order_le_one_periodic` | Unconditional `ZerosPeriodicFrom (recSeq N c u0) 1 0` for all integer linear recurrences of order `N ≤ 1`. | `[propext, Quot.sound]` |
   | `unconditional_order_two_signed_shift_periodic` | Unconditional `ZerosPeriodicFrom (recSeq 2 c u0) 2 0` for all order-2 recurrences `u_{k+2} = ± u_k`. | `[propext, Quot.sound]` |
   | `order6_pythagorean_critical_witness_audit` | Certifies `length = 6 > 5`, `a_0 ≠ 0`, exact agreement between `listRecurrence` and Gaussian-Pythagorean closed forms across `n = 0 .. 12` for both `B_0 = 24` ($u_8 = 52{,}969{,}170{,}756{,}096$) and `B_0 = 1`, `|(-7+24i)^n|^2 = 25^(2n)`, and `24 < 7 * (25 * L)` / `1 < 7 * (25 * L)` for all `L ≥ 1`. | `[propext, Classical.choice, Quot.sound]` |
   | **`order6_unit_kick_negative_at_69_digit_convergent`** | Proves `listRecurrence order6PythagoreanCoeffs order6UnitKickInit n = order6UnitKickClosedForm n` **for all `n : Nat`** AND **`listRecurrence ... order6UnitKickFirstNegIndex < 0`** at the `69`-digit 149th convergent denominator `q_149`. | `[propext, Classical.choice, Quot.sound]` |
   | **`order6_unit_kick_first_negative_minimality_and_composite_multiple`** | Proves `u_0 = 0`, **`∀ n : Nat, 1 ≤ n → n < q_149 → 0 < u_n`** across all `9.277 × 10^68` steps (exact minimality of `q_149`), `u_{q_149} < 0`, AND **`u_{2 * q_497} < 0`** at the `242`-digit composite non-convergent multiple `2 * q_497` (`a_498 = 353 > 100π`), plus `det H ≡ 6 ≠ 0 (mod 7)` (`order6_unit_kick_hankel_det_mod7_eq_six`, `0` axioms). | `[propext, Classical.choice, Quot.sound]` |
   | **`order6_variant_c_first_and_second_negative_indices`** | Proves inhomogeneous `Variant C` (`u_0 = 188 > 0`, minimal order `6` via `order6_variant_c_hankel_det_mod11_nonzero`) matches `order6VariantCClosedForm n` for all `n : Nat`, stays strictly positive for **`0 ≤ n < 27,513,881`**, flips negative at **`27,513,881`** (exact 1st negative index), stays strictly positive across **`27,513,881 < n < 1,563,788,298,087`**, and flips negative again at **`1,563,788,298,087`** (exact 2nd negative index). | `[propext, Classical.choice, Quot.sound]` |

2. **Zero-`sorry` Mathlib `v4.36.0` Exclusion & Exact-Threshold Reduction Modules (`mathlib_proofs/`):**
   - **`Order6NotTameClass.lean`:** Proves `exists_order6_recList_not_classesSatisfy_isTameClass` directly against the verbatim definitions of `SkolemPositivity.lean`.
   - **`Order6ExactThresholdEquivalence.lean`:** Proves with `0` `sorry`, `0` `native_decide`, and standard axioms `[propext, Classical.choice, Quot.sound]`:
     - **`unit_kick_neg_iff_exists_upper_approx`:** For every $n \ge 1$ and $\alpha = \frac{1}{4} + \frac{\arctan(1/7)}{\pi}$,
       $$u_n^{(1)} < 0 \iff \exists m \in \mathbb{Z},\quad 0 < m - n\alpha < \frac{1}{\pi}\arctan\!\left(\frac{1}{25 n}\right).$$
     - **`exactThreshold_gt_twenty_five_pi` & `upper_approx_iff_exceeds_exactThreshold`:** The exact threshold for upper approximations is
       $$\tau(q) := \frac{\pi}{q \arctan(1 / (25 q))} = 25\pi + \frac{\pi}{75 q^2} + O(q^{-4}) > 25\pi,$$
       with $u_q^{(1)} < 0 \iff \tau(q) < \lambda(p, q) := \frac{1}{q(p - q\alpha)}$ and automatic Legendre convergent bound $0 < \frac{p}{q} - \alpha < \frac{1}{25\pi q^2} < \frac{1}{2 q^2}$ (`upper_approx_legendre_bound`). At $j = 3241$ (`1,669` digits; `results/ouaknine_exact_threshold_witnesses.json`), $a_{3242} = 78 < 25\pi < \tau(q_{3241}) < \lambda_{3241} \approx 78.73281119$, making $q_{3241}$ the unique borderline negative convergent up to $j = 3300$.
     - **`multiple_propagation_and_quadratic_fiber_bound`:** Negativity at $k q$ ($k \ge 1$) implies negativity at $q$ and $25\pi k^2 < \lambda(p, q)$ (explaining why $q_{497}$ with $\lambda_{497} \approx 354.706$ has negative $q_{497}$ and $2 q_{497}$ [$100\pi \approx 314.16$], while $3 q_{497}$ [$225\pi \approx 706.86$] is positive).
     - **`ultimatePositivity_iff_coprime_exceedance_finite`:**
       $$(\forall^\infty n \text{ in } \texttt{Filter.atTop},\; 0 \le u_n^{(1)}) \iff \mathcal{E}_\alpha.\texttt{Finite},$$
       where $\mathcal{E}_\alpha = \{(p, q) \in \mathbb{Z} \times \mathbb{N} \mid 1 \le q \wedge \gcd(p, q) = 1 \wedge 0 < p - q\alpha \wedge \tau(q) < \lambda(p, q)\}$.
   - **`Order6CriticalThresholdPi.lean`:** Proves with `0` `sorry`, `0` `native_decide`, and zero linear-forms-in-logarithms dependencies:
     - **`two_gap_circle_predecessor` & `exists_unbounded_two_sided_directed_hits`:** Using an elementary two-turn Stern–Brocot convergent generator (`sbTurn`), proves that for every irrational $\alpha \in \mathbb{R}$, every phase $\beta \in \mathbb{R}$, and every $\varepsilon > 0$ ($\eta = \min(1/4, \varepsilon/5)$), there are arbitrarily large $n \in \mathbb{N}$ and $m \in \mathbb{Z}$ satisfying the two-sided window $\eta^2 < n(\beta - n\alpha - m) < 1 + \varepsilon$.
     - **`infinite_negatives_of_gt_pi_mul_with_subdominant_tail` & `not_eventually_nonneg_of_pure_critical_gt_pi`:** Whenever $\|l\| = \|z\| = 1$ ($l$ non-torsion), $R > 0$, $A > 0$, **$\pi A < |B|$**, and $n E(n) \to 0$, $u(n) = R^n\bigl((A n + C)(1 - \operatorname{Re}(l^n/z)) + B\operatorname{Im}(l^n/z) + E(n)\bigr)$ is strictly negative infinitely often—closing the $(\pi, 7)$ gap below `SkolemPositivity.IsCriticalClass 7` even in the presence of exponentially decaying subdominant roots ($O(n^d(|\rho|/R)^n) = o(1/n)$) at order $\ge 7$.

3. **`LiCayleyGrhPositivityBridge.lean` & 4-Algorithm Solver (`src/critical_lrs_solver.py`):**
   - **`LFunction_inv_conj` & `primitive_completedLFunction_zero_strip_and_involution` (`mathlib_proofs/LiCayleyGrhPositivityBridge.lean`):** Proves Schwarz conjugation symmetry $\chi^{-1}.\texttt{LFunction}(\bar{s}) = \overline{\chi.\texttt{LFunction}(s)}$ ($s \ne 1$) across arbitrary complex non-quadratic Dirichlet characters $\chi$, and proves every non-pole zero $\rho$ of primitive $\chi.\texttt{completedLFunction}$ satisfies $0 < \operatorname{Re}\rho < 1$ and $\chi.\texttt{completedLFunction}(1 - \bar{\rho}) = 0$.
   - **`multiset_liPositivity_iff_all_re_eq_half` & `completedLFunctionGRH_iff_multiset_ultimatePositivity`:** Via an angle-free $3 \times 3$ box pigeonhole alignment (`1 \le d \le 9^k`) on $(S^1)^k$, proves `CompletedLFunctionGRH` is equivalent to `UltimatePositivity` (`∀ᶠ n in Filter.atTop, 0 ≤ liSeq Z n`) of $\lambda_n(Z) = \sum_{\rho \in Z}(1 - \operatorname{Re}((1 - 1/\rho)^n))$ across all finite $(1 - \bar{\rho})$-symmetric zero multisets $Z$ (preserving multiplicities).
   - **`src/critical_lrs_solver.py`:** Pure-stdlib 4-algorithm engine implementing (1) exact $\tau(q) > \pi A / |B|$ + quadratic-fiber negative-set sieving (`q_149`, `2 * q_497`, borderline `q_3241`), (2) $O(\log N)$ Stern–Brocot positivity certificate compilation (`358` multiplications for `9.277e68` steps), (3) Baker-free $|B| > \pi A$ $O(\log N)$ negative-witness synthesis (`O(log q)` binary search on `yPos k`), and (4) Li–Cayley off-line zero-multiset violation detection.

4. **`google-deepmind/formal-conjectures` Benchmark Packet (`formal_conjectures/`):**
   - `Order6GaussianPythagoreanPositivity.lean`: Zero-`sorry` Mathlib `v4.36.0` companion defining the open question `Order6UnitKickUltimatePositivity`, proving `order6UnitKickUltimatePositivity_iff_coprimeExceedance_finite`, and certifying fast CI sanity checks (`order6VariantASeq_sign_change_at_1345` via 11-bit binary Gaussian exponentiation).
   - `PR_SUBMISSION_GUIDE.md`: Drop-in `FormalConjectures/Other/Order6SkolemPositivity.lean` module (`@[category research open, AMS 11]`, `answer(sorry)`).

5. **Two-Sided `SzpiroConjecture.OverRationals` Validation Target:**
   - `conductorExponent E := sInf (oggValues E)` applies Ogg–Saito's formula $f + m_p = v_p(\Delta) + 1$. Identifying `sInf (oggValues E)` with the textbook conductor exponent $f_{\text{true}}(E)$ requires **`IsLeast (oggValues E) (f_true E)`** (both existence of an encoded `IsTateForm` model at every prime including $p = 2, 3$ and absence of spuriously smaller exponents from non-minimal/misclassified models).

## Reproduction

```bash
# 1. Run standalone unit tests (Order-6 big-int + 69-digit CF witness, q_3241 threshold witness & Lean hygiene)
python3 -m unittest discover -s tests -v

# 2. (Optional) Fetch upstream 41 statement files from nielsr/alpoge-lean-statements & re-run full scan
bash scripts/fetch_statements.sh
python3 src/alpoge_41_spec_auditor.py

# 3. Verify all 8 SkolemSpecBridge challenge theorems across all 6 bundled Lean 4.36.0 checkers
python3 scripts/replay_alpoge_project03_6kernel.py \
  --target local-bridge \
  --write-json results/skolem_bridge_6kernel_verification.json

# 4. (Optional, inside any Lean v4.36.0 + Mathlib fc4f59e5 environment) Verify Mathlib & FormalConjectures modules
lake env lean mathlib_proofs/Order6NotTameClass.lean
lake env lean mathlib_proofs/Order6ExactThresholdEquivalence.lean
lake env lean mathlib_proofs/Order6CriticalThresholdPi.lean
lake env lean mathlib_proofs/LiCayleyGrhPositivityBridge.lean
lake env lean formal_conjectures/Order6GaussianPythagoreanPositivity.lean
```

## Acknowledgments

Many thanks to Joël Ouaknine for insightful comments on these Order-6 witnesses, including pointing out composite convergent-denominator multiples ($2 q_{497}$), the borderline approximation-coefficient witness at $q_{3241}$ ($a_{3242} = 78 < 25\pi < \tau(q_{3241}) < \lambda_{3241} \approx 78.73281$), and the `README` initial-vector mismatch and `13`-digit inhomogeneous second negative index ($n = 1{,}563{,}788{,}298{,}087$) on Variant C.

## License

All original code, Lean `v4.36.0` specification-bridge modules (`lean_skolem_bridge/` and `mathlib_proofs/`), exact-integer scripts, and documentation in this repository are released under the [MIT License](LICENSE). Upstream statement files fetched by `scripts/fetch_statements.sh` remain under the authorship and terms of Levent Alpöge (`statements_only.tar.gz`).
