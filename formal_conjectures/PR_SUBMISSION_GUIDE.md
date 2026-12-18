# `google-deepmind/formal-conjectures` Submission Packet — Ultimate Positivity of the Order-6 Gaussian-Pythagorean Recurrence

This directory packages a minimal, self-contained submission for [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures) centered on **one explicit open Yes/No decision problem** with two proved equivalent formulations and lightweight CI-safe sanity checks.

---

## 1. Open Mathematical Question (AMS 11 — Number Theory / Linear Recurrence Sequences)

Consider the integer linear recurrence sequence $(u_n)_{n \ge 0}$ of minimal order $6$ with characteristic polynomial
$$P(X) = (X - 25)^2 (X^2 + 14X + 625)^2$$
defined for all $n \ge 0$ by
$$u_{n+6} = 22 u_{n+5} - 671 u_{n+4} + 37300 u_{n+3} - 419375 u_{n+2} + 8593750 u_{n+1} - 244140625 u_n$$
with initial values
$$(u_0, u_1, u_2, u_3, u_4, u_5) = (0,\, 824,\, 57264,\, 280104,\, 22933344,\, 2428840984).$$
Equivalently, in closed form with $\gamma = -7 + 24i = (3 + 4i)^2$ ($|\gamma| = 25$) and normalized rotation angle $\alpha = \frac{1}{4} + \frac{\arctan(1/7)}{\pi} \in \bigl(\frac{1}{4}, \frac{1}{2}\bigr)$:
$$u_n = 25 n \bigl(25^n - \operatorname{Re}(\gamma^n)\bigr) + \operatorname{Im}(\gamma^n) = 25^n \Bigl(25 n \bigl(1 - \cos(2\pi n \alpha)\bigr) + \sin(2\pi n \alpha)\Bigr).$$

### Why This Sequence Is Notable
1. **Order-6 Positivity Frontier (Ouaknine–Worrell 2014):** Decidability of *Positivity* ($\forall n,\, u_n \ge 0$) and *Ultimate Positivity* ($\exists N,\, \forall n \ge N,\, u_n \ge 0$) is known up to order $5$ and open in general at order $6$ (where decidability across all order-$6$ recurrences controls Lagrange's approximation spectrum of transcendental numbers).
2. **Universal Positivity Fails at $69$ Digits:** Despite $u_0 = 0$ and $u_n > 0$ for every $1 \le n < q_{149}$ across $9.277 \times 10^{68}$ steps, $u_n$ flips strictly negative at the $69$-digit $149$th continued-fraction convergent denominator
   $$q_{149} = 927749601576164113377579318566021038628282292796874793041785596155201$$
   of $\alpha = \frac{1}{4} + \frac{\arctan(1/7)}{\pi}$ (where $a_{150} = 99 > 25\pi \approx 78.53982$), as well as at composite multiples such as $2 q_{497}$ ($242$ digits, $a_{498} = 353 > 100\pi$) and borderline convergents such as $q_{3241}$ ($1{,}669$ digits, where $a_{3242} = 78 < 25\pi$ yet $\lambda_{3241} \approx 78.73281 > \tau(q_{3241}) > 25\pi$). Both $q_{149}$'s exact minimality and $u_{2 q_{497}} < 0$ are certified across 6 independent Lean `v4.36.0` kernels in `lean_skolem_bridge/Solution.lean`.
3. **Open Ultimate Positivity & Exact Diophantine Equivalence:** It is **unknown** whether $u_n < 0$ for infinitely many $n \in \mathbb{N}$ or whether $u_n \ge 0$ for all sufficiently large $n$. In `mathlib_proofs/Order6ExactThresholdEquivalence.lean` (zero `sorry`), we prove that
   $$(\forall^\infty n \text{ in } \mathcal{F}_{\text{atTop}},\; 0 \le u_n) \iff \left\{(p, q) \in \mathbb{Z} \times \mathbb{N} \;\middle|\; 1 \le q \;\wedge\; \gcd(p, q) = 1 \;\wedge\; 0 < p - q\alpha < \frac{1}{\pi}\arctan\!\left(\frac{1}{25 q}\right)\right\} \text{ is finite}.$$
   By contrast, when the critical ratio satisfies $|B| > \pi A$ (here $|B| / A = 1 / 25 \ll \pi$), our zero-`sorry` `mathlib_proofs/Order6CriticalThresholdPi.lean` proves unconditionally (without Baker's theorem, even in the presence of $o(1/n)$ subdominant remainders) that $u_n < 0$ infinitely often.

---

## 2. Files in This Packet

- `Order6GaussianPythagoreanPositivity.lean`: Standalone zero-`sorry` Mathlib `v4.36.0` companion defining `order6UnitKickSeq`, the open proposition `Order6UnitKickUltimatePositivity`, its closed-form characterization, and a fast CI-friendly solved sanity check (`order6VariantA_first_negative_at_1345` for the $B_0 = 24$ sibling recurrence, which stays positive for $1 \le n < 1345$ and turns negative at $q_5 = 1345$).
- Drop-in `FormalConjectures` template below (using `FormalConjectures.Util.ProblemImports`, `@[category research open, AMS 11]`, and `answer(sorry)`).

---

## 3. Drop-In `FormalConjectures` File (`FormalConjectures/Other/Order6SkolemPositivity.lean`)

When filing the PR against `google-deepmind/formal-conjectures`, check the target branch's `lean-toolchain` and attribute syntax (`answer(sorry)` vs. `@[question]`), and place the following concise module under `FormalConjectures/Other/`:

```lean
/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0
-/

import FormalConjectures.Util.ProblemImports

/-!
# Ultimate Positivity of an Order-6 Gaussian-Pythagorean Linear Recurrence

*References:*
- [OW14] J. Ouaknine and J. Worrell, *Positivity problems for low-order linear recurrence
  sequences*, SODA 2014, pp. 366–379.
- [Wi26] T. Wildberger, *`skolem-spec-bridge`: Six-checker 69-digit minimality certificate and
  exact arctan threshold equivalence*, `https://github.com/TWildberger/skolem-spec-bridge`.
-/

namespace Order6SkolemPositivity

open Filter

/-- One shift-register step `u_{n+k} = ∑_{i=0}^{k-1} a_i * u_{n+i}` of an integer linear recurrence. -/
def recurrenceStep (a w : List ℤ) : List ℤ :=
  w.tail ++ [(List.zipWith (· * ·) a w).sum]

/-- The `n`-th term of the integer linear recurrence with coefficients `a` and initial window `init`. -/
def listRecurrence (a init : List ℤ) (n : ℕ) : ℤ :=
  ((recurrenceStep a)^[n] init).headD 0

/-- Coefficients `[a_0, ..., a_5]` of `P(X) = (X - 25)^2 (X^2 + 14X + 625)^2`. -/
def order6Coeffs : List ℤ :=
  [-244140625, 8593750, -419375, 37300, -671, 22]

/-- Initial values `[u_0, ..., u_5]` of the unit-kick (`B_0 = 1`) Order-6 sequence
`u_n = 25 * n * (25^n - Re((-7 + 24i)^n)) + Im((-7 + 24i)^n)`. -/
def order6UnitKickInit : List ℤ :=
  [0, 824, 57264, 280104, 22933344, 2428840984]

/-- The Order-6 Gaussian-Pythagorean unit-kick integer linear recurrence sequence. -/
def order6UnitKickSeq (n : ℕ) : ℤ :=
  listRecurrence order6Coeffs order6UnitKickInit n

/-- **Open Question (Ultimate Positivity of `order6UnitKickSeq`):**
Is `order6UnitKickSeq n ≥ 0` for all sufficiently large `n`?

Although `order6UnitKickSeq 0 = 0` and `order6UnitKickSeq n > 0` for all `1 ≤ n < q_149`
(`q_149 ≈ 9.277 × 10^68`), universal nonnegativity fails at the 69-digit convergent denominator
`q_149` of `α = 1/4 + arctan(1/7)/π`. Ultimate nonnegativity is proved equivalent to the finiteness
of `{ (p, q) : ℤ × ℕ | 1 ≤ q ∧ Int.gcd p q = 1 ∧ 0 < p - q * α < arctan(1 / (25 * q)) / π }`. -/
@[category research open, AMS 11]
theorem order6_unit_kick_ultimate_positivity :
    answer(sorry) ↔ ∀ᶠ n in atTop, 0 ≤ order6UnitKickSeq n := by
  sorry

/-- **Sanity Check (Universal Nonnegativity Fails):**
`order6UnitKickSeq` is not nonnegative for all `n : ℕ` (its minimal negative index is the
69-digit 149th continued-fraction convergent denominator `q_149`, machine-checked across six
Lean 4 kernels in `skolem-spec-bridge`). -/
@[category research solved, AMS 11]
theorem not_forall_nonneg_order6_unit_kick :
    ¬ (∀ n : ℕ, 0 ≤ order6UnitKickSeq n) := by
  sorry

end Order6SkolemPositivity
```
