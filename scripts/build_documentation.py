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


def stage_docgen(modules: list[str], env: dict[str, str], phase: str) -> None:
    """Collect docInfo in bounded Lake invocations, then render the SQLite DB."""
    import hashlib
    import json
    import sqlite3

    docbuild = ROOT / "docbuild"
    manifest = json.loads((docbuild / "lake-manifest.json").read_text(encoding="utf-8"))
    package_dir = (docbuild / manifest["packagesDir"]).resolve()
    docgen = package_dir / "doc-gen4"
    config = docgen / "lakefile.lean"

    def git(directory: Path, *args: str) -> str:
        return subprocess.check_output(["git", *args], cwd=directory, text=True).strip()

    # Each source URI is determined from the checked-out package as upstream
    # would do, but before Lake constructs thousands of asynchronous jobs.
    directories = [ROOT, docbuild]
    for package in manifest["packages"]:
        if package["type"] == "path":
            directories.append((docbuild / package["dir"]).resolve())
        elif package["type"] == "git":
            directory = package_dir / package["name"].strip("«»")
            if git(directory, "rev-parse", "HEAD") != package["rev"]:
                raise RuntimeError(f"Unpinned package checkout: {directory}")
            directories.append(directory)

    for directory in dict.fromkeys(directories):
        remote = git(directory, "remote", "get-url", "origin")
        if remote.startswith("git@") and remote.endswith(".git"):
            host, path = remote[4:-4].split(":", 1)
            base = f"https://{host}/{path}"
        elif remote.startswith("https://"):
            base = remote.removesuffix(".git")
        else:
            raise RuntimeError(f"Unsupported source remote for {directory}")
        if len(base.removeprefix("https://").split("/")) < 3:
            raise RuntimeError(f"Invalid source remote for {directory}")
        commit = git(directory, "rev-parse", "HEAD")
        prefix = git(directory, "rev-parse", "--show-prefix").strip("/")
        uri = f"{base}/blob/{commit}" + (f"/{prefix}" if prefix else "")
        (directory / ".dufetellemath-docgen-source").write_text(uri + "\n", encoding="utf-8")

    original = config.read_text(encoding="utf-8")
    start = original.index("package_facet srcUri.github (pkg) : String := Job.async do")
    end = original.index("/-- The `vscode://` URI", start)
    # Keep upstream path and line-link construction. Replace only the
    # subprocess-based repository metadata lookup in this transient checkout.
    replacement = """package_facet srcUri.github (pkg) : String := .pure <$> do
  let uri ← IO.FS.readFile (pkg.dir / ".dufetellemath-docgen-source")
  return "/".intercalate (uri.trimAsciiEnd.copy :: filteredPath pkg.config.srcDir)

"""
    config.write_text(original[:start] + replacement + original[end:], encoding="utf-8")

    build_dir = DOC_ROOT.parent.resolve()
    database = build_dir / "api-docs.db"
    ordered = sorted(modules, key=lambda mod: (-mod.count("."), mod))
    batch_size = 512
    checkpoint = build_dir / "dfm-doc-checkpoint.json"
    revision = git(ROOT, "rev-parse", "HEAD")
    module_digest = hashlib.sha256("\n".join(ordered).encode()).hexdigest()

    def db_digest() -> str:
        with database.open("rb") as stream:
            return hashlib.file_digest(stream, "sha256").hexdigest()

    def check_database() -> None:
        db = sqlite3.connect(database)
        try:
            if db.execute("PRAGMA wal_checkpoint(TRUNCATE)").fetchone()[0] != 0:
                raise RuntimeError("Documentation database has an active writer")
            if db.execute("PRAGMA quick_check").fetchall() != [("ok",)]:
                raise RuntimeError("Documentation database failed SQLite quick_check")
        finally:
            db.close()

    def verify_markers(count: int, full: bool = False) -> None:
        expected = [*ordered[:count], *(["FullDocumentation"] if full else [])]
        missing = [mod for mod in expected if not (build_dir / "doc-data" / f"{mod}.doc").is_file()]
        if missing:
            raise RuntimeError(f"Checkpoint missing docInfo markers: {missing[:10]}")
        db = sqlite3.connect(database)
        try:
            indexed = {row[0] for row in db.execute("SELECT name FROM modules")}
            if absent := set(expected) - indexed:
                raise RuntimeError(f"Checkpoint missing database modules: {sorted(absent)[:10]}")
        finally:
            db.close()

    def save_checkpoint(count: int, full: bool) -> None:
        verify_markers(count, full)
        check_database()
        state = {"revision": revision, "module_digest": module_digest,
                 "completed": count, "full": full, "database_sha256": db_digest()}
        checkpoint.write_text(json.dumps(state, sort_keys=True) + "\n", encoding="utf-8")
        print(f"Committed documentation checkpoint: {count}/{len(ordered)}, full={full}", flush=True)

    def restore_checkpoint(count: int, full: bool) -> None:
        state = json.loads(checkpoint.read_text(encoding="utf-8"))
        if (state["revision"], state["module_digest"], state["completed"], state["full"]) != (
                revision, module_digest, count, full):
            raise RuntimeError("Documentation checkpoint revision or phase mismatch")
        if db_digest() != state["database_sha256"]:
            raise RuntimeError("Restored documentation database has a different hash")
        verify_markers(count, full)
        check_database()
        print(f"Restored verified checkpoint: {count}/{len(ordered)}, full={full}", flush=True)

    try:
        if phase in ("all", "cold"):
            # This small initial target initializes the shared database.
            subprocess.run(["lake", "-d", "docbuild", "-R", "build", "@DufetelleMath/+LSV.Guide:docInfo"],
                           cwd=ROOT, env=env, check=True)
            if not database.is_file():
                raise RuntimeError("docInfo smoke test did not create its database")
            offset = 0
        elif phase == "remaining":
            restore_checkpoint(min(batch_size, len(ordered)), False)
            offset = batch_size
        else:
            restore_checkpoint(len(ordered), True)
            offset = len(ordered)

        if phase != "render":
            stop = min(batch_size, len(ordered)) if phase == "cold" else len(ordered)
            for index in range(offset, stop, batch_size):
                batch = ordered[index:min(index + batch_size, stop)]
                print(f"docInfo {index + 1}-{index + len(batch)} / {len(ordered)}", flush=True)
                subprocess.run(["lake", "-d", "docbuild", "build",
                                *[f"@DufetelleMath/+{module}:docInfo" for module in batch]],
                               cwd=ROOT, env=env, check=True)
            if phase == "cold":
                save_checkpoint(stop, False)
                return
            # Ensure the actual full aggregate and its import edges are in the DB.
            subprocess.run(["lake", "-d", "docbuild", "build", "+FullDocumentation:docInfo"],
                           cwd=ROOT, env=env, check=True)
            save_checkpoint(len(ordered), True)
            if phase == "remaining":
                return

        # Exactly the pinned doc-gen4 generateHtmlDocs command, from a fresh
        # process instead of within the full Lake job graph.
        executable = docgen / ".lake/build/bin/doc-gen4"
        if not executable.is_file():
            raise RuntimeError(f"Missing renderer binary: {executable}")
        subprocess.run(["lake", "-d", "docbuild", "env", str(executable), "fromDb",
                        "--build", str(build_dir), "--manifest", str(build_dir / "doc-manifest.json"),
                        str(database), "FullDocumentation", "Init", "Std", "Lake", "Lean"],
                       cwd=ROOT, env=env, check=True)
    finally:
        config.write_text(original, encoding="utf-8")
        for directory in dict.fromkeys(directories):
            (directory / ".dufetellemath-docgen-source").unlink(missing_ok=True)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, default=ROOT / "verification/local/api-doc-coverage.json")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--prepare-only", action="store_true", help="Write the full import and inventory without rendering.")
    mode.add_argument("--check-only", action="store_true", help="Check an existing generated reference.")
    parser.add_argument("--staged", action="store_true", help="Collect module data in bounded batches before rendering.")
    parser.add_argument("--staged-phase", choices=("all", "cold", "remaining", "render"), default="all")
    args = parser.parse_args()
    if args.staged_phase != "all" and not args.staged:
        parser.error("--staged-phase requires --staged")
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
        env = {**os.environ, "DOCGEN_SRC": os.getenv("DOCGEN_SRC", "github")}
        if args.staged:
            if env["DOCGEN_SRC"] != "github":
                raise ValueError("Staged rendering requires GitHub source URLs")
            stage_docgen(modules, env, args.staged_phase)
            if args.staged_phase in ("cold", "remaining"):
                return
        else:
            subprocess.run(["lake", "-d", "docbuild", "build", "+FullDocumentation:docs"],
                           cwd=ROOT, env=env, check=True)
    repair_attribution_link()
    if not args.check_only:
        from documentation_index import install
        install(DOC_ROOT, len(modules))
    subprocess.run(["python3", "scripts/check_api_docs.py", "--loaded-modules", str(inventory),
                    "--coverage-output", str(args.out), "--navigation"], cwd=ROOT, check=True)


if __name__ == "__main__":
    main()
