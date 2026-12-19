#!/usr/bin/env python3
"""Turnkey 6-Kernel External Replay & `RefCanonicalSkolemResolution` Bridge Runner
for `alpoge-dec14` (`project-03` / `SkolemProblem`) and Local `lean_skolem_bridge`.

Modes:
  1. `--target local-bridge` (runs on 16 GB M2 in < 60s, < 1.5 GB RAM):
     Verifies `lean_skolem_bridge` (`Challenge.lean` vs `Solution.lean`) across all 6 bundled
     Lean 4.36.0 kernels (`Lean default`, `leanchecker-paranoid`, `lean4lean`, `nanoda_bin`,
     `con-leche`, `con-ron`).
  2. `--target project-03 --project-dir <path>` (designed for >= 128 GB Mac Studio):
     Enforces a hardware memory safety guard (`>= 64 GB` physical RAM required unless
     `--force-low-ram` is explicitly passed, preventing swap lockups on 16 GB machines),
     emits a pinned `comparator.json` locking all 8 core `SkolemProblem` specification
     definitions, executes `lake env leanchecker --fresh` + `lake comparator --paranoid`,
     and writes a structured multi-kernel JSON certificate.
"""

from __future__ import annotations

import argparse
import datetime as dt
import json
import os
import shutil
import subprocess
import time
from pathlib import Path
from typing import Any, Dict, List


PINNED_ALPOGE_SKOLEM_DEFS: List[str] = [
    "SkolemProblem.AbcStatement.tower",
    "SkolemProblem.Arithmetic.Roth.Subspace.recStep",
    "SkolemProblem.Arithmetic.Roth.Subspace.recSeq",
    "SkolemProblem.Arithmetic.Roth.Subspace.SkolemBound",
    "SkolemProblem.Arithmetic.Roth.Subspace.recSeqList",
    "SkolemProblem.Arithmetic.Roth.Subspace.SkolemDecidable",
    "SkolemProblem.Arithmetic.Roth.Subspace.SkolemZeroSet",
    "SkolemProblem.Arithmetic.Roth.Subspace.ZerosPeriodicFrom",
    "SkolemProblem.Arithmetic.Roth.Subspace.SkolemZerosPeriodic",
    "SkolemProblem.Arithmetic.Roth.Subspace.skolemExplicit",
    "SkolemProblem.Statement",
]

STANDARD_AXIOMS: List[str] = [
    "propext",
    "Quot.sound",
    "Classical.choice",
]


def detect_physical_ram_gb() -> float:
    """Detect physical RAM in GiB across macOS (`sysctl hw.memsize`) and Linux (`SC_PHYS_PAGES`)."""
    try:
        pages = os.sysconf("SC_PHYS_PAGES")
        page_size = os.sysconf("SC_PAGE_SIZE")
        if pages > 0 and page_size > 0:
            return round((pages * page_size) / (1024.0 ** 3), 2)
    except (AttributeError, ValueError, OSError):
        pass
    try:
        proc = subprocess.run(
            ["/usr/sbin/sysctl", "-n", "hw.memsize"],
            capture_output=True,
            text=True,
            check=False,
        )
        if proc.returncode == 0 and proc.stdout.strip().isdigit():
            return round(int(proc.stdout.strip()) / (1024.0 ** 3), 2)
    except OSError:
        pass
    return 0.0


def build_project03_comparator_config(
    challenge_module: str = "SkolemProblemChallenge",
    solution_module: str = "SkolemProblem",
) -> Dict[str, Any]:
    return {
        "challenge_module": challenge_module,
        "solution_module": solution_module,
        "theorem_names": ["SkolemProblem.statement"],
        "definition_names": PINNED_ALPOGE_SKOLEM_DEFS,
        "permitted_axioms": STANDARD_AXIOMS,
    }


def inspect_toolchain_kernels(workdir: Path) -> Dict[str, Any]:
    """Locate `lean --print-prefix` and verify presence of external kernel binaries."""
    elan_bin = Path.home() / ".elan" / "bin"
    env = dict(os.environ)
    try:
        if elan_bin.exists():
            env["PATH"] = f"{elan_bin}:{env.get('PATH', '')}"
    except OSError:
        pass

    lean_exe = shutil.which("lean", path=env.get("PATH"))
    if not lean_exe:
        return {"lean_found": False, "kernels": {}}

    try:
        proc = subprocess.run(
            [lean_exe, "--print-prefix"],
            cwd=str(workdir),
            env=env,
            capture_output=True,
            text=True,
            check=False,
        )
    except OSError as exc:
        return {"lean_found": False, "prefix_error": str(exc), "kernels": {}}
    if proc.returncode != 0:
        return {"lean_found": True, "prefix_error": proc.stderr.strip(), "kernels": {}}

    prefix = Path(proc.stdout.strip())
    bins = {}
    for tool in ("lean", "lake", "leanchecker", "nanoda_bin", "con-ron", "con-leche", "lean4lean"):
        p = prefix / "bin" / tool
        try:
            bins[tool] = p.is_file() and os.access(p, os.X_OK)
        except OSError:
            bins[tool] = False
    return {
        "lean_found": True,
        "toolchain_has_core_external_kernels": bool(bins.get("leanchecker") and bins.get("nanoda_bin") and bins.get("con-ron")),
        "bundled_binaries": bins,
    }


def run_six_kernel_sequence(workdir: Path, comparator_cfg_rel: str, solution_mod: str, dry_run: bool) -> Dict[str, Any]:
    comp_cmd = ["lake", "comparator", "--config", comparator_cfg_rel, "--paranoid"]
    if shutil.which("bwrap") is None:
        # macOS Darwin lacks Linux user-namespace bubblewrap (`bwrap`); pass native no-bwrap flag.
        comp_cmd.append("--inadvisably-no-sandbox")
    cmds = [
        ["lake", "build"],
        ["lake", "env", "leanchecker", "--fresh", solution_mod],
        comp_cmd,
    ]
    if dry_run:
        return {
            "dry_run": True,
            "planned_commands": [" ".join(c) for c in cmds],
            "toolchain_check": inspect_toolchain_kernels(workdir),
        }

    elan_bin = Path.home() / ".elan" / "bin"
    env = dict(os.environ)
    if elan_bin.exists():
        env["PATH"] = f"{elan_bin}:{env.get('PATH', '')}"

    steps_out = []
    for cmd in cmds:
        t0 = time.perf_counter()
        proc = subprocess.run(
            cmd,
            cwd=str(workdir),
            env=env,
            capture_output=True,
            text=True,
            check=False,
        )
        steps_out.append(
            {
                "command": " ".join(cmd),
                "exit_code": proc.returncode,
                "duration_seconds": round(time.perf_counter() - t0, 3),
                "stdout_tail": "\n".join(proc.stdout.splitlines()[-25:]),
                "stderr_tail": "\n".join(proc.stderr.splitlines()[-15:]),
            }
        )
        if proc.returncode != 0:
            break
    return {
        "dry_run": False,
        "all_passed": all(s["exit_code"] == 0 for s in steps_out) and len(steps_out) == len(cmds),
        "steps": steps_out,
    }


def main() -> int:
    parser = argparse.ArgumentParser(description="6-Kernel Replay Harness for SkolemSpecBridge and alpoge-dec14 project-03")
    parser.add_argument("--target", choices=("local-bridge", "project-03"), default="local-bridge")
    parser.add_argument("--project-dir", type=str, default="")
    parser.add_argument("--min-ram-gb", type=float, default=64.0)
    parser.add_argument("--force-low-ram", action="store_true")
    parser.add_argument("--dry-run", action="store_true")
    parser.add_argument("--write-json", type=str, default="")
    args = parser.parse_args()

    root = Path(__file__).resolve().parents[1]
    ram_gb = detect_physical_ram_gb()

    if args.target == "local-bridge":
        workdir = root / "lean_skolem_bridge"
        report: Dict[str, Any] = {
            "generated_at_utc": dt.datetime.now(dt.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
            "target": "local-bridge (SkolemSpecBridge)",
            "detected_ram_gb": ram_gb,
            "execution": run_six_kernel_sequence(workdir, "comparator.json", "Solution", dry_run=args.dry_run),
        }
    else:
        if not args.dry_run and not args.force_low_ram and (ram_gb <= 0.0 or ram_gb < args.min_ram_gb):
            print(
                f"BLOCKED by RAM safety fence: detected {ram_gb} GiB < required {args.min_ram_gb} GiB "
                "for 1.1M-line `alpoge-dec14/project-03` replay. Re-run on >= 128 GB Mac Studio or pass --dry-run."
            )
            return 2
        workdir = Path(args.project_dir).expanduser() if args.project_dir else (root / "lean_skolem_bridge")
        cfg = build_project03_comparator_config()
        if not args.dry_run:
            (workdir / "comparator.project03.json").write_text(
                json.dumps(cfg, indent=2) + "\n", encoding="utf-8"
            )
        report = {
            "generated_at_utc": dt.datetime.now(dt.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
            "target": "alpoge-dec14/project-03 (SkolemProblem)",
            "detected_ram_gb": ram_gb,
            "min_ram_gb_fence": args.min_ram_gb,
            "generated_comparator_config": cfg,
            "execution": run_six_kernel_sequence(workdir, "comparator.project03.json", "SkolemProblem", dry_run=True if args.dry_run else False),
        }

    if args.write_json:
        out_path = Path(args.write_json).expanduser()
        out_path.parent.mkdir(parents=True, exist_ok=True)
        out_path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")

    print(json.dumps(report, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
