#!/usr/bin/env python3
"""Verify the toolchain and the Git checkouts resolved by Lake."""

import json
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]


def command(*args, cwd=ROOT):
    return subprocess.check_output(args, cwd=cwd, text=True).strip()


def main():
    toolchain = (ROOT / "lean-toolchain").read_text(encoding="utf-8").strip()
    match = re.fullmatch(r"leanprover/lean4:v(.+)", toolchain)
    if match is None:
        raise ValueError(f"Unsupported toolchain pin: {toolchain}")
    version = match[1]
    lean = command("lean", "--version")
    lake = command("lake", "--version")
    if not lean.startswith(f"Lean (version {version},") or f"(Lean version {version})" not in lake:
        raise ValueError(f"Lean and Lake must match {toolchain}\n{lean}\n{lake}")

    manifest = json.loads((ROOT / "lake-manifest.json").read_text(encoding="utf-8"))
    docs_manifest = json.loads((ROOT / "docbuild/lake-manifest.json").read_text(encoding="utf-8"))
    mathlib_pin = (ROOT / "MATHLIB_REV").read_text(encoding="utf-8").strip()
    root_pins = {package["name"]: package.get("rev") for package in manifest["packages"]}
    docs_pins = {package["name"]: package.get("rev") for package in docs_manifest["packages"]}
    if not re.fullmatch(r"[0-9a-f]{40}", mathlib_pin) or root_pins.get("mathlib") != mathlib_pin:
        raise ValueError("The Lake manifest must pin Mathlib to MATHLIB_REV")
    for name, revision in root_pins.items():
        if docs_pins.get(name) != revision:
            raise ValueError(f"The library and documentation use different pins for {name}")
    if (ROOT / "docbuild/lean-toolchain").read_text(encoding="utf-8").strip() != toolchain:
        raise ValueError("The library and documentation pin different Lean toolchains")
    packages_dir = ROOT / manifest["packagesDir"]
    print(lean)
    print(lake)
    for package in manifest["packages"]:
        name = package["name"]
        if package["type"] != "git":
            raise ValueError(f"No Git checkout pin is defined for {name}")
        path = packages_dir / name
        expected = package["rev"]
        if name == "mathlib" and (path / "lean-toolchain").read_text(encoding="utf-8").strip() != toolchain:
            raise ValueError("Mathlib and the project pin different Lean toolchains")
        if Path(command("git", "rev-parse", "--show-toplevel", cwd=path)).resolve() != path.resolve():
            raise ValueError(f"{name} is missing its own Git checkout")
        actual = command("git", "rev-parse", "HEAD", cwd=path)
        if actual != expected:
            raise ValueError(f"{name}: expected {expected}, found {actual}")
        if command("git", "status", "--porcelain", "--untracked-files=normal", cwd=path):
            raise ValueError(f"{name} has local source changes or untracked files")
        print(f"{name} {actual}")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        sys.exit(f"Dependency verification failed: {error}")
