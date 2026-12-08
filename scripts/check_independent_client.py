#!/usr/bin/env python3
"""Build a separate Lake package against the specified local DufetelleMath source."""

import argparse
import json
import os
from pathlib import Path
import subprocess
import tempfile

from library_inventory import ROOT

PUBLIC_REPOSITORY = "https://github.com/dufeteller/dufetelle-math.git"

CLIENT = """
import Foundations.Analysis.DiscreteGronwall
import DufetelleMath.Probability.FiniteHorizonBrownian
import DufetelleMath.StochasticCalculus.DeterministicRestart

open scoped BigOperators

theorem client_zero_budget (u : ℕ → ℝ) (N : ℕ) {c : ℝ} (hc : 0 ≤ c)
    (hu : ∀ k ≤ N, u k ≤ c * ∑ j ∈ Finset.range k, u j) :
    ∀ k ≤ N, u k ≤ 0 := by
  intro k hk
  simpa only [zero_mul] using
    DufetelleMath.Analysis.finite_discrete_gronwall_exp u N 0 c le_rfl hc
      (by simpa only [zero_add] using hu) k hk

#check @DufetelleMath.StochasticCalculus.brownian_restart
"""

FINANCE_IMPORT = "import DufetelleMath.MathematicalFinance.MomentRegularity\n"
FINANCE_CHECKS = """
#check @DufetelleMath.MathematicalFinance.reciprocal_conditional_moment_regularity
#check @DufetelleMath.PartialDifferentialEquations.marginal_preserving_flux_coercivity
"""


def check(source: Path, cache: Path, revision: str | None = None,
          proof_file: Path | None = None) -> None:
    with tempfile.TemporaryDirectory(prefix="dufetelle-independent-client-") as directory:
        root = Path(directory)
        toolchain = (source / "lean-toolchain").read_text(encoding="utf-8")
        (root / "lean-toolchain").write_text(toolchain, encoding="utf-8")
        if revision is None:
            dependency = "path = " + json.dumps(str(source))
            proof = FINANCE_IMPORT + CLIENT + FINANCE_CHECKS
        else:
            dependency = f'git = "{PUBLIC_REPOSITORY}"\nrev = {json.dumps(revision)}'
            proof = CLIENT
        if proof_file is not None:
            proof = proof_file.read_text(encoding="utf-8")
        (root / "lakefile.toml").write_text(
            'name = "IndependentClient"\ndefaultTargets = ["IndependentClient"]\n\n'
            '[[require]]\nname = "DufetelleMath"\n' + dependency
            + '\n\n[[lean_lib]]\nname = "IndependentClient"\n', encoding="utf-8")
        packages = root / ".lake/packages"
        packages.mkdir(parents=True)
        dependency_manifest = json.loads((source / "lake-manifest.json").read_text(encoding="utf-8"))
        for dependency in dependency_manifest["packages"]:
            name = dependency["name"]
            (packages / name).symlink_to((cache / name).resolve(strict=True), target_is_directory=True)
        audit = (source / "scripts/CheckLeanProof.lean").read_text(encoding="utf-8")
        (root / "IndependentClient.lean").write_text(proof + "\n" + audit, encoding="utf-8")
        env = {**os.environ, "MATHLIB_NO_CACHE_ON_UPDATE": "1"}
        subprocess.run(["lake", "update", "DufetelleMath"], cwd=root, env=env, check=True)
        resolved = json.loads((root / "lake-manifest.json").read_text(encoding="utf-8"))["packages"]
        required = {pkg["name"]: pkg["rev"] for pkg in dependency_manifest["packages"]}
        actual = {pkg["name"]: pkg["rev"] for pkg in resolved
                  if pkg["type"] == "git" and pkg["name"] != "DufetelleMath"}
        if actual != required:
            raise ValueError(f"Independent project resolved unexpected dependency revisions: {actual}")
        client_package = next(pkg for pkg in resolved if pkg["name"] == "DufetelleMath")
        if revision is None:
            if client_package["type"] != "path" or (root / client_package["dir"]).resolve() != source:
                raise ValueError("Independent project did not select the intended local source")
        elif client_package["type"] != "git" or client_package["rev"] != revision:
            raise ValueError("Independent project did not resolve the intended public commit")
        subprocess.run(["lake", "build"], cwd=root, env=env, check=True)
    print("Independent Lake installation and client proof verified with the pinned dependencies.")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", type=Path, default=ROOT)
    parser.add_argument("--cache", type=Path, default=ROOT / ".lake/packages")
    parser.add_argument("--git-revision", help="Build a client of this full commit SHA from public GitHub.")
    parser.add_argument("--proof", type=Path, help="Build and audit this standalone Lean client.")
    args = parser.parse_args()
    check(args.source.resolve(strict=True), args.cache.resolve(strict=True), args.git_revision, args.proof)


if __name__ == "__main__":
    main()
