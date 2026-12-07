#!/usr/bin/env python3
"""Build, inventory and audit every Lake library module in this checkout."""

from __future__ import annotations

import argparse
from collections import Counter
import gzip
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import tomllib


ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / "verification/local/library-inventory"
CONTRACT = ROOT / "verification/baselines/library-v2-reference.jsonl.gz"
AXIOMS = frozenset({"propext", "Classical.choice", "Quot.sound"})
AXIOM_MANIFEST = ROOT / "verification/Chapter15Axioms.lean"
CONTRACT_FIELDS = (
    "name", "module", "kind", "visibility", "universes", "type_fingerprint",
    "definition_fingerprint", "is_class", "is_protected", "is_coercion",
    "is_simp", "instance_priority", "structure_fields", "axioms",
)


def project_sources() -> dict[str, Path]:
    """Lake's configured libraries define ownership, regardless of imports."""
    config = tomllib.loads((ROOT / "lakefile.toml").read_text())
    sources = {}
    for library in config["lean_lib"]:
        source_dir = ROOT / library.get("srcDir", ".")
        for root in library.get("roots", [library["name"]]):
            base = source_dir.joinpath(*root.split("."))
            paths = [base.with_suffix(".lean"), *base.rglob("*.lean")]
            for path in paths:
                if path.is_file():
                    name = ".".join(path.relative_to(source_dir).with_suffix("").parts)
                    if sources.setdefault(name, path) != path:
                        raise ValueError(f"Two source files provide {name}")
    return dict(sorted(sources.items()))


def source_digest(paths: dict[str, Path]) -> str:
    digest = hashlib.sha256()
    for path in [*paths.values(), ROOT / "lean-toolchain", ROOT / "lake-manifest.json", ROOT / "lakefile.toml"]:
        digest.update(path.relative_to(ROOT).as_posix().encode() + b"\0")
        digest.update(hashlib.sha256(path.read_bytes()).digest())
    return digest.hexdigest()


def json_rows(path: Path):
    open_fn = gzip.open if path.suffix == ".gz" else open
    with open_fn(path, "rt", encoding="utf-8") as stream:
        for line in stream:
            yield json.loads(line)


def json_line(value: dict) -> bytes:
    return (json.dumps(value, ensure_ascii=False, sort_keys=True, separators=(",", ":")) + "\n").encode()


def deterministic_archive(path: Path, rows) -> None:
    with path.open("wb") as file, gzip.GzipFile(filename="", fileobj=file, mode="wb", mtime=0) as zipped:
        for row in rows:
            zipped.write(json_line(row))


def build(paths: dict[str, Path]) -> None:
    # Keep command lines below portable process argument limits.
    batch = []
    size = 0
    for module in paths:
        if size + len(module) > 80_000:
            subprocess.run(["lake", "build", *batch], cwd=ROOT, check=True)
            batch, size = [], 0
        batch.append("+" + module)
        size += len(module) + 2
    if batch:
        subprocess.run(["lake", "build", *batch], cwd=ROOT, check=True)


def stable_import_order(paths: dict[str, Path]) -> list[str]:
    # Some historical surfaces contain duplicate names with defeq types but
    # different binder annotations. Keep the original root order when adding
    # a new entry so the all-library import has a stable presentation.
    reference_path = CONTRACT.with_suffix("").with_suffix(".modules")
    if not reference_path.is_file():
        return list(paths)
    historical = reference_path.read_text(encoding="utf-8").splitlines()
    historical_set = set(historical)
    return [module for module in historical if module in paths] + [
        module for module in paths if module not in historical_set
    ]


def inventory(paths: dict[str, Path], temp: Path) -> None:
    imports = temp / "project-modules.txt"
    imports.write_text("".join(module + "\n" for module in paths), encoding="utf-8")
    program = temp / "LibraryInventoryDriver.lean"
    source = (ROOT / "scripts/LibraryInventory.lean").read_text(encoding="utf-8")
    program.write_text("".join(f"import {module}\n" for module in stable_import_order(paths)) + "\n" + source, encoding="utf-8")
    relocations = temp / "relocations.tsv"
    mapping = ROOT / "verification/module-relocations.json"
    data = json.loads(mapping.read_text(encoding="utf-8"))["modules"] if mapping.is_file() else []
    relocations.write_text("".join(f"{row['canonical']}\t{row['historical']}\n" for row in data),
                           encoding="utf-8")
    env = {**os.environ, "DUFETELLE_INVENTORY_OUT": str(temp), "DUFETELLE_INVENTORY_MODULES": str(imports),
           "DUFETELLE_INVENTORY_RELOCATIONS": str(relocations)}
    subprocess.run(["lake", "env", "lean", str(program)], cwd=ROOT, env=env, check=True)


def collect_contract(path: Path, paths: dict[str, Path]) -> tuple[dict, dict]:
    manifest = set(re.findall(r"^#print axioms (\S+)", AXIOM_MANIFEST.read_text(), re.M))
    seen = set()
    actual = {}
    stats = Counter()
    axioms = set()
    for row in json_rows(path):
        name = row["name"]
        if name in seen:
            raise ValueError(f"Duplicate declaration {name}")
        seen.add(name)
        if row["module"] not in paths:
            raise ValueError(f"{name} is attributed to unknown module {row['module']}")
        axioms.update(row["axioms"])
        if set(row["axioms"]) - AXIOMS or row["kind"] == "axiom":
            raise ValueError(f"Forbidden axiom in {name}: {row['axioms']}")
        if name in manifest or row["visibility"] == "public":
            actual[name] = {field: row[field] for field in CONTRACT_FIELDS}
        stats[row["visibility"]] += 1
        stats["located"] += row["location"] is not None
        stats["documented"] += bool(row["doc"])
        stats["instances_with_priority"] += row["instance_priority"] is not None
        stats["simp"] += row["is_simp"]
        stats["statement_edges"] += len(row["type_dependencies"])
        stats["value_edges"] += len(row["value_dependencies"] or ())
    if missing := manifest - seen:
        raise ValueError(f"Missing declarations from the strong-realization audit: {sorted(missing)}")
    if not seen:
        raise ValueError("Empty inventory")
    return actual, {
        "declarations": len(seen), "modules": len(paths), "axioms": sorted(axioms),
        "historical_strong_realization_declarations": len(manifest), "counts": dict(sorted(stats.items())),
        "source_sha256": source_digest(paths), "lean": (ROOT / "lean-toolchain").read_text().strip(),
        "mathlib": (ROOT / "MATHLIB_REV").read_text().strip(), "schema": 1,
    }

def check_reference_manifest(paths: dict[str, Path]) -> dict:
    stem = CONTRACT.with_suffix("").with_suffix("")
    meta = json.loads(stem.with_suffix(".json").read_text(encoding="utf-8"))
    digest = hashlib.sha256(CONTRACT.read_bytes()).hexdigest()
    if meta["schema"] != 1 or meta["contract_sha256"] != digest:
        raise ValueError("Reference contract differs from its manifest")
    expected = set(stem.with_suffix(".modules").read_text(encoding="utf-8").splitlines())
    if not expected or len(expected) != meta["modules"]:
        raise ValueError("Wrong number of historical modules")
    if missing := expected - paths.keys():
        raise ValueError("Missing historical imports:\n" + "\n".join(sorted(missing)))
    return meta


def record_reference(path: Path, actual: dict, summary: dict, paths: dict[str, Path]) -> None:
    if path.suffixes[-2:] != [".jsonl", ".gz"]:
        raise ValueError("Reference paths must end in .jsonl.gz")
    stem = path.with_suffix("").with_suffix("")
    manifest = stem.with_suffix(".json")
    modules = stem.with_suffix(".modules")
    for artifact in (path, manifest, modules):
        if artifact.exists():
            raise FileExistsError(f"Reference already exists: {artifact}")
    path.parent.mkdir(parents=True, exist_ok=True)
    deterministic_archive(path, (actual[name] for name in sorted(actual)))
    meta = {
        **summary,
        "base_commit": subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip(),
        "contract_sha256": hashlib.sha256(path.read_bytes()).hexdigest(),
        "protected_declarations": len(actual),
    }
    manifest.write_text(json.dumps(meta, sort_keys=True, indent=2) + "\n", encoding="utf-8")
    modules.write_text("".join(module + "\n" for module in paths), encoding="utf-8")


def read_declaration_renames() -> dict:
    path = ROOT / "verification/declaration-renames.json"
    if not path.is_file():
        return {}
    manifest = json.loads(path.read_text(encoding="utf-8"))
    rows = manifest["declarations"]
    previous = {row["old"] for row in rows}
    current = {row["current"] for row in rows}
    retired = [row["retired_alias"] for row in rows if "retired_alias" in row]
    if (manifest["schema"] != 1 or len(previous) != len(rows) or len(current) != len(rows)
            or len(retired) != len(set(retired)) or previous & current
            or set(retired) & (previous | current)):
        raise ValueError("Invalid declaration rename manifest")
    return {row["old"]: row for row in rows}


def check_declaration_renames(actual: dict, renames: dict) -> None:
    for old, rename in renames.items():
        name = rename["current"]
        current = actual.get(name)
        if old in actual or rename.get("retired_alias") in actual:
            raise ValueError(f"A retired name still resolves for {name}")
        if (not current or current["kind"] != "theorem" or current["module"] != rename["module"]
                or current["type_fingerprint"] != rename["type_fingerprint"]
                or sorted(current["axioms"]) != rename["axioms"]):
            raise ValueError(f"Renamed declaration did not preserve the checked interface: {old} → {name}")


def check_reference(actual: dict, reference: Path, expected_count: int, renames: dict) -> None:
    errors = []
    observed = set()
    for expected in json_rows(reference):
        name = expected["name"]
        if name in observed:
            raise ValueError(f"Duplicate reference declaration {name}")
        observed.add(name)
        current_name = renames[name]["current"] if name in renames else name
        if current_name not in actual:
            errors.append(f"{name}: declaration missing (expected {current_name})")
            continue
        current = actual[current_name]
        diff = [field for field in CONTRACT_FIELDS if field not in ("name", "module")
                and current[field] != expected[field]]
        if diff:
            errors.append(f"{name}: changed {', '.join(diff)}")
    if not observed or len(observed) != expected_count:
        raise ValueError("Wrong number of reference declarations")
    if errors:
        raise ValueError(f"Library interface regressions ({len(errors)}):\n" + "\n".join(errors[:50]))


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, default=OUT)
    parser.add_argument("--use-built", action="store_true", help="Reuse existing Lean objects.")
    parser.add_argument("--record-reference", type=Path, help="Record a new immutable reference contract.")
    args = parser.parse_args()
    paths = project_sources()
    args.out.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="library-inventory-", dir=args.out.parent) as tmp:
        temp = Path(tmp)
        if not args.use_built:
            build(paths)
        inventory(paths, temp)
        actual, summary = collect_contract(temp / "declarations.jsonl", paths)
        renames = read_declaration_renames()
        check_declaration_renames(actual, renames)
        summary["checked_declaration_renames"] = len(renames)
        if CONTRACT.is_file():
            reference = check_reference_manifest(paths)
            check_reference(actual, CONTRACT, reference["protected_declarations"], renames)
            summary["reference_protected_declarations"] = reference["protected_declarations"]
        elif args.record_reference is None:
            raise ValueError(f"Missing reference contract {CONTRACT.relative_to(ROOT)}")
        if args.record_reference is not None:
            record_reference(args.record_reference, actual, summary, paths)
        variants = sorted(json_rows(temp / "variants.jsonl"), key=lambda row: (row["name"], row["module"]))
        if any(set(row["axioms"]) - AXIOMS or row["kind"] == "axiom" for row in variants):
            raise ValueError("Forbidden axiom in an overlapping module occurrence")
        summary["overlapping_occurrences"] = len(variants)
        summary["distinct_overlapping_names"] = len({row["name"] for row in variants})
        summary["additional_compiled_occurrences"] = sum(not row["selected"] for row in variants)
        for stem in ("modules", "declarations", "variants"):
            target = f"{stem}.jsonl.gz"
            if stem == "modules":
                data = sorted(json_rows(temp / "modules.jsonl"), key=lambda row: row["module"])
            elif stem == "variants":
                data = variants
            else:
                data = json_rows(temp / "declarations.jsonl")
            deterministic_archive(temp / target, data)
            shutil.move(temp / target, args.out / target)
        (args.out / "summary.json").write_bytes(json_line(summary))
        print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
