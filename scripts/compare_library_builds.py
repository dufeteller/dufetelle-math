#!/usr/bin/env python3
"""Compare build times for two committed source trees with the same package cache."""

from __future__ import annotations

import argparse
import json
import os
from pathlib import Path
import platform
import resource
import subprocess
import tempfile
import time

from library_inventory import ROOT


TARGETS = ["+LSV.StrongExistence", "VerificationImports"]
LOCAL_EDIT = Path("Foundations/MeasureTheory/PowerIntegrability.lean")


def git_text(*args: str) -> str:
    return subprocess.check_output(["git", *args], cwd=ROOT, text=True).strip()


def archive(commit: str, target: Path) -> None:
    with subprocess.Popen(["git", "archive", commit], cwd=ROOT, stdout=subprocess.PIPE) as source:
        subprocess.run(["tar", "-xf", "-", "-C", str(target)], stdin=source.stdout, check=True)
        if source.wait():
            raise subprocess.CalledProcessError(source.returncode, source.args)


def measure(checkout: Path, log_path: Path) -> dict:
    command = ["lake", "build", *TARGETS]
    before = resource.getrusage(resource.RUSAGE_CHILDREN)
    start = time.monotonic()
    with log_path.open("w", encoding="utf-8") as log:
        process = subprocess.run(command, cwd=checkout, stdout=log, stderr=subprocess.STDOUT)
    seconds = time.monotonic() - start
    after = resource.getrusage(resource.RUSAGE_CHILDREN)
    if process.returncode:
        raise RuntimeError(f"Build failed, see {log_path}")
    return {
        "elapsed_seconds": round(seconds, 3),
        "user_cpu_seconds": round(after.ru_utime - before.ru_utime, 3),
        "system_cpu_seconds": round(after.ru_stime - before.ru_stime, 3),
    }


def build_artifact_bytes(checkout: Path) -> int:
    return sum(path.stat().st_size for path in (checkout / ".lake/build").rglob("*") if path.is_file())


def trial(commit: str, cache: Path, output: Path, scratch: Path, full_check: bool = False) -> dict:
    logs = output / commit
    logs.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="dufetelle-build-", dir=scratch) as name:
        checkout = Path(name)
        archive(commit, checkout)
        (checkout / ".lake").mkdir()
        (checkout / ".lake/packages").symlink_to(cache, target_is_directory=True)
        clean = measure(checkout, logs / "clean-project.log")
        result = {
            "commit": commit,
            "clean_project_build": clean,
            "clean_artifact_bytes": build_artifact_bytes(checkout),
            "warm_build": measure(checkout, logs / "warm.log"),
        }
        original = (checkout / LOCAL_EDIT).read_bytes()
        with (checkout / LOCAL_EDIT).open("a", encoding="utf-8") as file:
            file.write("\n/- Local comment-only edit for build measurement. -/\n")
        result["after_comment_edit"] = measure(checkout, logs / "comment-edit.log")
        if full_check:
            (checkout / LOCAL_EDIT).write_bytes(original)
            with (logs / "complete-inventory.log").open("w", encoding="utf-8") as log:
                subprocess.run(["python3", "scripts/library_inventory.py"], cwd=checkout,
                               stdout=log, stderr=subprocess.STDOUT, check=True)
            result["complete_inventory"] = json.loads(
                (checkout / "verification/local/library-inventory/summary.json").read_text())
            with (logs / "independent-client.log").open("w", encoding="utf-8") as log:
                subprocess.run(["python3", str(ROOT / "scripts/check_independent_client.py"),
                                "--source", str(checkout), "--cache", str(cache)], cwd=ROOT,
                               stdout=log, stderr=subprocess.STDOUT, check=True)
            result["independent_client"] = "passed"
        return result


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("reference")
    parser.add_argument("candidate")
    parser.add_argument("--out", type=Path, default=ROOT / "verification/local/build-comparison")
    parser.add_argument("--full-candidate", action="store_true", help="Also check every candidate module and an independent client.")
    parser.add_argument("--scratch", type=Path, default=Path(tempfile.gettempdir()))
    args = parser.parse_args()
    commits = [git_text("rev-parse", "--verify", f"{revision}^{{commit}}")
               for revision in (args.reference, args.candidate)]
    pins = ["lean-toolchain", "MATHLIB_REV", "lake-manifest.json"]
    for path in pins:
        if git_text("show", f"{commits[0]}:{path}") != git_text("show", f"{commits[1]}:{path}"):
            raise ValueError(f"{path} differs between the two commits")
    cache = (ROOT / ".lake/packages").resolve(strict=True)
    args.out.mkdir(parents=True, exist_ok=True)
    platform_info = {
        "system": platform.system(), "machine": platform.machine(), "logical_cpus": os.cpu_count(),
        "lean_toolchain": git_text("show", f"{commits[0]}:lean-toolchain"),
        "mathlib": git_text("show", f"{commits[0]}:MATHLIB_REV"),
    }
    reference = trial(commits[0], cache, args.out, args.scratch)
    (args.out / "reference.json").write_text(json.dumps(reference, indent=2) + "\n", encoding="utf-8")
    candidate = trial(commits[1], cache, args.out, args.scratch, full_check=args.full_candidate)
    report = {
        "command": ["lake", "build", *TARGETS],
        "environment": platform_info,
        "package_cache": "Shared pinned dependencies; project build trees are fresh and separate.",
        "local_edit": str(LOCAL_EDIT),
        "reference": reference,
        "candidate": candidate,
    }
    report_path = args.out / "comparison.json"
    report_path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(report_path)


if __name__ == "__main__":
    main()
