#!/usr/bin/env python3
"""Build a doc-gen4 reference covering every configured library module."""

import argparse
import os
from pathlib import Path
import posixpath
import re
import subprocess

from library_inventory import ROOT, project_sources, stable_import_order

DOC_ROOT = ROOT / "docbuild/.lake/build/doc"
ATTRIBUTION_PAGE = "Foundations/Probability/FiniteIncrementReconstruction.html"
ATTRIBUTION_TARGET = "HasIndepIncrements/IsGaussianProcess.html"


def repair_attribution_link() -> None:
    # Doc-gen treats the short Mathlib source file in this docstring as a
    # local project module. Link directly to the pinned source being credited.
    page = DOC_ROOT / ATTRIBUTION_PAGE
    text = page.read_text(encoding="utf-8")
    pin = (ROOT / "MATHLIB_REV").read_text(encoding="utf-8").strip()
    source = (f"https://github.com/leanprover-community/mathlib4/blob/{pin}/"
              f"Mathlib/Probability/Independence/Process/{ATTRIBUTION_TARGET.removesuffix('.html')}.lean")
    directory = posixpath.dirname(ATTRIBUTION_PAGE)

    def replace(match: re.Match) -> str:
        relative = match[1]
        if relative.startswith(("https://", "http://")):
            return match[0]
        if posixpath.normpath(posixpath.join(directory, relative)) == ATTRIBUTION_TARGET:
            return f'href="{source}"'
        return match[0]

    repaired = re.sub(r'href="([^"]*HasIndepIncrements/IsGaussianProcess[.]html)"', replace, text)
    if repaired != text:
        page.write_text(repaired, encoding="utf-8")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, default=ROOT / "verification/local/api-doc-coverage.json")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--prepare-only", action="store_true", help="Write the full import and inventory without rendering.")
    mode.add_argument("--check-only", action="store_true", help="Check an existing generated reference.")
    args = parser.parse_args()
    modules = stable_import_order(project_sources())
    compiler_input = ROOT / "docbuild/FullDocumentation.lean"
    if not args.check_only:
        compiler_input.write_text("".join(f"import {module}\n" for module in modules)
                                  + "\n/-! Complete DufetelleMath API reference. -/\n", encoding="utf-8")
    inventory = args.out.parent / "documentation-modules.txt"
    inventory.parent.mkdir(parents=True, exist_ok=True)
    inventory.write_text("".join(module + "\n" for module in modules), encoding="utf-8")
    if args.prepare_only:
        return
    if not args.check_only:
        # The pinned renderer traces empty doc-data markers. Refresh HTML
        # even when SQLite changed without invalidating the final render.
        (DOC_ROOT.parent / "doc-data/FullDocumentation--module.docs_built").unlink(missing_ok=True)
        subprocess.run(["lake", "-d", "docbuild", "build", "+FullDocumentation:docs"], cwd=ROOT,
                       env={**os.environ, "DOCGEN_SRC": os.getenv("DOCGEN_SRC", "github")}, check=True)
    repair_attribution_link()
    if not args.check_only:
        from documentation_index import install
        install(DOC_ROOT, len(modules))
    subprocess.run(["python3", "scripts/check_api_docs.py", "--loaded-modules", str(inventory),
                    "--coverage-output", str(args.out), "--navigation"], cwd=ROOT, check=True)


if __name__ == "__main__":
    main()
