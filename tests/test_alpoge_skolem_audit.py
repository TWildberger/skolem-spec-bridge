"""Unit tests for the 41-file Alpöge specification auditor, Order-6 Positivity witness,
Lean 4 `SkolemSpecBridge` artifact invariants, and `project-03` 6-kernel replay harness.
"""

from __future__ import annotations

import hashlib
import json
import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))
sys.path.insert(0, str(ROOT / "scripts"))

import alpoge_41_spec_auditor as auditor  # noqa: E402
import critical_lrs_solver as cls  # noqa: E402
import replay_alpoge_project03_6kernel as replay  # noqa: E402


class TestAlpogeSkolemAudit(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.stmt_dir = ROOT / "data" / "alpoge-lean-statements" / "statements_only"
        if cls.stmt_dir.is_dir() and any(cls.stmt_dir.glob("*.lean")):
            cls.summary = auditor.run_full_alpoge_audit(cls.stmt_dir)
        else:
            summary_json = ROOT / "results" / "alpoge_41_spec_audit_summary.json"
            cls.summary = json.loads(summary_json.read_text(encoding="utf-8"))
            # Always re-execute the live mathematical witnesses directly from stdlib Python
            cls.summary["skolem_executable_witnesses"] = {
                "convention_reversal_witness": auditor.verify_skolem_convention_reversal_witness(),
                "order6_ouaknine_worrell_critical_witness": auditor.construct_order6_critical_positivity_witness(),
                "frontier_order5_tower_metrics": auditor.compute_skolem_tower_metrics(),
            }

    def test_all_41_files_scanned(self) -> None:
        self.assertEqual(self.summary["files_audited"], 41)
        self.assertEqual(self.summary["total_lines"], 7424)
        self.assertGreaterEqual(self.summary["total_declarations"], 1100)
        self.assertEqual(self.summary["ollama_vram_gb"], 0.0)

    def test_head_to_head_tcc_vs_openai_math(self) -> None:
        h2h = self.summary["head_to_head_vs_openai_math"]
        self.assertEqual(h2h["alpoge_TCC_EPSILON_UNVERIFIED"], 0)
        self.assertEqual(h2h["alpoge_TCC_FORALL_CONTINUATION_VACUITY"], 0)
        self.assertEqual(h2h["alpoge_TCC_AUTOIMPLICIT_MISSING"], 1)

        # Verify ArtinHolomorphy.lean is the exact 1/41 file omitting autoImplicit=false
        artin = next(f for f in self.summary["files"] if f["file_name"] == "ArtinHolomorphy.lean")
        self.assertFalse(artin["auto_implicit_false"])
        self.assertTrue(artin["uses_module_system"])

    def test_dual_recurrence_convention_reversal(self) -> None:
        rev = self.summary["skolem_executable_witnesses"]["convention_reversal_witness"]
        self.assertTrue(rev["reversed_equivalence_holds_100pct"])
        self.assertTrue(rev["unreversed_diverges_on_asymmetric_coeffs"])

    def test_order6_ouaknine_worrell_critical_witness(self) -> None:
        w = self.summary["skolem_executable_witnesses"]["order6_ouaknine_worrell_critical_witness"]
        self.assertEqual(w["order"], 6)
        self.assertEqual(w["dominant_count"], 6)
        self.assertTrue(w["closed_form_matches_lrs_30_steps"])
        self.assertTrue(w["closed_form_B1_matches_lrs_30_steps"])
        self.assertEqual(w["u8_exact_B24"], 52969170756096)
        self.assertEqual(w["first_negative_index_B24"], 1345)
        self.assertEqual(w["init_6_unit_kick_B1"], [0, 824, 57264, 280104, 22933344, 2428840984])
        self.assertTrue(w["B1_strictly_positive_exact_bigint_10000"])
        self.assertIsNone(w["first_nonpositive_index_B1_through_10000"])
        self.assertEqual(w["min_normalized_B1_index_n_1_to_10000"], 1345)
        self.assertEqual(
            w["first_negative_index_B1_exact_str"],
            "927749601576164113377579318566021038628282292796874793041785596155201",
        )
        self.assertEqual(w["first_negative_index_B1_digits"], 69)
        self.assertEqual(w["first_negative_index_B1_convergent_j"], 149)
        self.assertEqual(w["first_negative_index_B1_next_partial_quotient"], 99)
        self.assertEqual(
            w["init_6_inhomogeneous_z0_5_12_13"],
            [188, 3804, 1114044, 26598684, 321724, 23747587164],
        )
        self.assertTrue(w["closed_form_inhomogeneous_C_matches_lrs_30_steps"])
        self.assertTrue(w["coeff_0_nonzero"])
        self.assertTrue(w["inside_IsCriticalClass_7"])
        self.assertFalse(w["is_oscillating_class"])
        self.assertFalse(w["is_stable_class"])
        self.assertLess(w["critical_ratio_B24_over_A_at_L1"], 7.0)
        self.assertLess(w["critical_ratio_B1_over_A_at_L1"], 7.0)

    def test_frontier_order5_tower_metrics(self) -> None:
        tm = self.summary["skolem_executable_witnesses"]["frontier_order5_tower_metrics"]
        self.assertEqual(tm["frontier_order_N"], 5)
        self.assertIn("tower_6(570)", tm["skolemExplicit_5_1_tower"])
        self.assertEqual(tm["signsExplicit_5_1_tower"], "tower_7(611)")
        self.assertFalse(tm["physically_executable_by_direct_enumeration"])

    def test_lean_bridge_source_hygiene_and_prefix_lock(self) -> None:
        bridge_dir = ROOT / "lean_skolem_bridge"
        chal = (bridge_dir / "Challenge.lean").read_text(encoding="utf-8")
        sol = (bridge_dir / "Solution.lean").read_text(encoding="utf-8")
        marker = "theorem skolem_periodic_implies_canonical_resolution"

        chal_body = chal.split("namespace SkolemSpecBridge", 1)[1]
        sol_body = sol.split("namespace SkolemSpecBridge", 1)[1]
        chal_prefix = chal_body.split(marker, 1)[0] + marker
        self.assertTrue(sol_body.startswith(chal_prefix))

        # All proof modules must contain zero non-comment sorry / native_decide / axiom
        checked_lean_files = [
            bridge_dir / "MinimalityAlgebra.lean",
            bridge_dir / "MinimalityData.lean",
            bridge_dir / "Solution.lean",
            bridge_dir / "SkolemBridge.lean",
            ROOT / "mathlib_proofs" / "Order6NotTameClass.lean",
            ROOT / "mathlib_proofs" / "Order6ExactThresholdEquivalence.lean",
            ROOT / "mathlib_proofs" / "Order6InhomogeneousThresholdEquivalence.lean",
            ROOT / "mathlib_proofs" / "Order6CriticalThresholdPi.lean",
            ROOT / "mathlib_proofs" / "Order8MultiFrequencyPositivity.lean",
            ROOT / "mathlib_proofs" / "LiCayleyGrhPositivityBridge.lean",
            ROOT / "mathlib_proofs" / "CriticalPositivityMasterClassification.lean",
            ROOT / "formal_conjectures" / "Order6GaussianPythagoreanPositivity.lean",
        ]
        for lean_path in checked_lean_files:
            self.assertTrue(lean_path.is_file(), f"Missing expected Lean proof module: {lean_path}")
            clean = auditor.strip_lean_comments_preserve_newlines(
                lean_path.read_text(encoding="utf-8")
            )
            self.assertNotRegex(clean, r"\bsorry\b")
            self.assertNotRegex(clean, r"\bnative_decide\b")
            self.assertNotRegex(clean, r"\baxiom\b")

        comp_cfg = json.loads((bridge_dir / "comparator.json").read_text(encoding="utf-8"))
        for expected_thm in (
            "SkolemSpecBridge.order6_unit_kick_negative_at_69_digit_convergent",
            "SkolemSpecBridge.order6_unit_kick_first_negative_minimality_and_composite_multiple",
            "SkolemSpecBridge.order6_variant_c_first_and_second_negative_indices",
        ):
            self.assertIn(expected_thm, comp_cfg["theorem_names"])

        thresh_witness_path = ROOT / "results" / "ouaknine_exact_threshold_witnesses.json"
        self.assertTrue(thresh_witness_path.is_file())
        tw = json.loads(thresh_witness_path.read_text(encoding="utf-8"))
        self.assertEqual(tw["borderline_a_next_lt_25_pi_but_lambda_gt_tau_up_to_3300"], [3241])
        self.assertTrue(tw["witness_q3241_borderline"]["u_n_strictly_negative"])
        self.assertTrue(tw["witness_q3241_borderline"]["a_next_lt_25_pi"])
        self.assertTrue(tw["witness_q3241_borderline"]["lambda_gt_tau_q"])
        self.assertTrue(tw["witness_2_mul_q497"]["u_n_strictly_negative"])
        self.assertFalse(tw["witness_3_mul_q497"]["u_n_strictly_negative"])
        self.assertTrue((ROOT / "formal_conjectures" / "PR_SUBMISSION_GUIDE.md").is_file())

    def test_project03_replay_harness_ram_fence_and_dry_run(self) -> None:
        cfg = replay.build_project03_comparator_config()
        self.assertIn("SkolemProblem.statement", cfg["theorem_names"])
        self.assertIn("SkolemProblem.Arithmetic.Roth.Subspace.SkolemZeroSet", cfg["definition_names"])

        proc = subprocess.run(
            [sys.executable, str(ROOT / "scripts" / "replay_alpoge_project03_6kernel.py"), "--target", "project-03", "--dry-run"],
            capture_output=True,
            text=True,
            check=True,
        )
        payload = json.loads(proc.stdout)
        self.assertTrue(payload["execution"]["dry_run"])

    def test_four_algorithm_critical_lrs_and_li_cayley_solver(self) -> None:
        # Algorithm 1: Exact arctan threshold sieve catching q_149, 2*q_497, and borderline q_3241
        sieve = cls.sieve_exact_threshold_negatives(
            25,
            1,
            cls.pythagorean_order6_alpha_scaled,
            max_cf_index=3300,
            precision_digits=3600,
        )
        self.assertIn(149, sieve["primitive_negative_convergents"])
        self.assertIn(497, sieve["primitive_negative_convergents"])
        self.assertEqual(sieve["borderline_convergents"], [3241])
        self.assertTrue(
            any(h.convergent_index == 497 and h.multiplier_k == 2 for h in sieve["hits"])
        )
        self.assertFalse(
            any(h.convergent_index == 497 and h.multiplier_k == 3 for h in sieve["hits"])
        )

        # Algorithm 2: O(log N) Stern-Brocot positivity certificate covering 9.277e68 steps
        cert = cls.compile_stern_brocot_positivity_certificate(
            cls.pythagorean_order6_alpha_scaled,
            start_cf_index=3,
            end_cf_index=148,
        )
        self.assertEqual(cert["step_count"], 146)
        self.assertEqual(cert["certified_horizon_digits"], 69)
        self.assertLess(cert["total_dyadic_ball_multiplications"], 400)

        # Algorithm 3: Baker-free |B| > pi * A negative witness synthesizer (B > pi*A and B < -pi*A)
        beta_fn = lambda s, _pi_s: (s * 3) // 10
        w_pos = cls.synthesize_supercritical_pi_witness(
            1.0,
            3.20,
            -2.5,
            cls.pythagorean_order6_alpha_scaled,
            beta_fn,
            min_index_N=10 ** 12,
            subdominant_M=500.0,
            subdominant_s=0.85,
        )
        w_neg = cls.synthesize_supercritical_pi_witness(
            1.0,
            -3.25,
            4.0,
            cls.pythagorean_order6_alpha_scaled,
            beta_fn,
            min_index_N=10 ** 12,
            subdominant_M=500.0,
            subdominant_s=0.85,
        )
        for wit in (w_pos, w_neg):
            self.assertFalse(wit["ultimate_positivity"])
            self.assertTrue(wit["strictly_negative_certified"])
            self.assertGreaterEqual(wit["witness_index_n"], 10 ** 12)
            self.assertLess(wit["eta_sq_lower_bound"], wit["n_times_delta_n"])
            self.assertLess(wit["n_times_delta_n"], wit["one_plus_eps_upper_bound"])

        # Algorithm 4: Li-Cayley GRH zero-multiset positivity & off-line 1 - conj(rho) pair detector
        on_line = cls.analyze_li_cayley_zero_multiset([0.5 + 14.134725j, 0.5 - 10.224j])
        self.assertTrue(on_line["all_on_critical_line"])
        self.assertTrue(on_line["li_sequence_ultimately_nonnegative"])
        self.assertIsNone(on_line["first_negative_li_index"])

        rho_off = 0.54 + 21.022j
        rho_sym = 1.0 - rho_off.conjugate()  # 0.46 + 21.022j (1 - conj(rho))
        off_line = cls.analyze_li_cayley_zero_multiset([0.5 + 14.134725j, rho_off, rho_sym])
        self.assertFalse(off_line["all_on_critical_line"])
        self.assertFalse(off_line["li_sequence_ultimately_nonnegative"])
        self.assertEqual(off_line["first_negative_li_index"], 4088)
        self.assertLess(off_line["first_negative_li_value"], 0.0)

        # Algorithm 5: Mixed-degree multi-frequency Order-8 collapse witness synthesizer (ratio 1/4225 << pi)
        w5 = cls.synthesize_mixed_degree_multifreq_witness(
            65.0,
            1.0 / 65.0,
            0.0,
            cls.hypotenuse65_alpha1_scaled,
            cls.hypotenuse65_alpha2_scaled,
            min_index_N=10 ** 12,
            precision_digits=400,
        )
        self.assertFalse(w5["ultimate_positivity"])
        self.assertTrue(w5["strictly_negative_certified"])
        self.assertGreaterEqual(w5["witness_index_n"], 10 ** 12)
        self.assertLess(w5["effective_ratio_B2_over_A"], 0.001)

        # Algorithm 6: Equal-degree Order-10 simultaneous O(1/n) Diophantine shield auditor
        w6 = cls.audit_order10_simultaneous_shield(
            65.0,
            1.0,
            65.0,
            1.0,
            cls.hypotenuse65_alpha1_scaled,
            cls.hypotenuse65_alpha2_scaled,
            max_cf_steps=300,
            precision_digits=700,
        )
        self.assertEqual(w6["required_simultaneous_exponent"], 1.0)
        self.assertEqual(w6["simultaneous_shield_breach_indices"], [])
        self.assertGreater(w6["min_observed_joint_shield_ratio"], 10.0)

    def test_critical_positivity_master_classification_capstone(self) -> None:
        src_path = ROOT / "mathlib_proofs" / "CriticalPositivityMasterClassification.lean"
        verif_path = ROOT / "results" / "critical_positivity_master_verification.json"

        self.assertTrue(src_path.is_file())
        self.assertTrue(verif_path.is_file())

        src_bytes = src_path.read_bytes()
        sha256 = hashlib.sha256(src_bytes).hexdigest()

        src_text = src_bytes.decode("utf-8")
        clean = auditor.strip_lean_comments_preserve_newlines(src_text)
        self.assertIn("set_option autoImplicit false", clean)
        self.assertIn("set_option relaxedAutoImplicit false", clean)
        self.assertIn("namespace CriticalPositivityMaster", clean)

        for required_import in (
            "import Order6NotTameClass",
            "import Order6CriticalThresholdPi",
            "import Order6ExactThresholdEquivalence",
            "import Order6InhomogeneousThresholdEquivalence",
            "import Order8MultiFrequencyPositivity",
            "import LiCayleyGrhPositivityBridge",
            "import Mathlib.Algebra.LinearRecurrence",
        ):
            self.assertIn(required_import, clean)

        expected_theorems = (
            "strictNormalizedMargin_implies_ultimatePositivity",
            "strictNormalizedMargin_rawRemainder_implies_ultimatePositivity",
            "nonnegDominantPart_not_sufficient_counterexample",
            "unitCircle_simultaneous_return_times",
            "singleNegativeLead_implies_frequently_neg_and_not_ultimatePositivity",
            "ambientTorus_spurious_negative_counterexample",
            "geometric_subdominant_tail_rescaled_tendsto_zero",
            "not_eventually_nonneg_of_gt_pi_mul_with_geometric_tail",
            "critical_tail_band_sandwich",
            "critical_tail_band_iff_of_finite_ambiguity",
            "critical_zero_tail_specialization",
            "listRecurrence_isSolution_linearRecurrence",
            "listRecurrence_eq_mkSol",
            "toMathlibLinearRecurrence_charPoly_map_rat",
            "flagship_witnesses_are_mathlib_linearRecurrence_solutions",
            "criticalPositivityMasterClassification",
        )
        for thm_name in expected_theorems:
            self.assertIn(f"theorem {thm_name}", clean)
            self.assertIn(f"``CriticalPositivityMaster.{thm_name}", clean)

        meta = json.loads(verif_path.read_text(encoding="utf-8"))
        self.assertEqual(meta["sha256"], sha256)
        self.assertEqual(meta["line_count"], len(src_text.splitlines()))
        self.assertEqual(meta["hygiene_and_kernel_audit"]["sorry_count"], 0)
        self.assertEqual(meta["hygiene_and_kernel_audit"]["native_decide_count"], 0)
        self.assertEqual(meta["hygiene_and_kernel_audit"]["custom_axiom_count"], 0)
        self.assertEqual(meta["hygiene_and_kernel_audit"]["compiler_warnings"], 0)
        self.assertEqual(meta["hygiene_and_kernel_audit"]["lean_compile_exit_code"], 0)
        self.assertEqual(meta["hygiene_and_kernel_audit"]["leanchecker_replay"]["exit_code"], 0)
        self.assertEqual(
            meta["hygiene_and_kernel_audit"]["allowed_axioms"],
            ["propext", "Classical.choice", "Quot.sound"],
        )
        self.assertFalse(
            meta["arms_verified"]["arm5_mathlib_linear_recurrence_and_master_capstone"][
                "claims_exhaustive_order6_plus_decidability"
            ]
        )

        a_stable = [-4, 4, 1]
        win = [1, -1, 7]
        for n in range(40):
            u_n = win[0]
            self.assertEqual(u_n, (2 ** n) + ((-2) ** n) - 1)
            self.assertGreaterEqual((2 ** n) + ((-2) ** n), 0)
            if n % 2 == 1:
                self.assertEqual(u_n, -1)
            nxt = sum(c * x for c, x in zip(a_stable, win))
            win = win[1:] + [nxt]


if __name__ == "__main__":
    unittest.main()
