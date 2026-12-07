#!/usr/bin/env python3
"""Check the historical public interface against the current Lean environment."""

import csv
import json
from pathlib import Path
import sys

from library_inventory import read_declaration_renames

ROOT = Path(__file__).resolve().parents[1]
AUDIT = ROOT / "verification/audit"
LOCAL = ROOT / "verification/local"
FIELDS = ["name", "kind", "universe_parameters", "type_fingerprint", "transitive_axioms"]


def read_declarations(path):
    with path.open(encoding="utf-8", newline="") as file:
        reader = csv.DictReader(file, delimiter="\t")
        if reader.fieldnames != FIELDS:
            raise ValueError(f"Unexpected declaration baseline schema in {path}")
        declarations = {}
        for row in reader:
            name = row.pop("name")
            if not name or None in row or None in row.values() or name in declarations:
                raise ValueError(f"Malformed or duplicate declaration {name!r} in {path}")
            declarations[name] = row
        if not declarations:
            raise ValueError(f"No declarations in {path}")
        return declarations


def main():
    loaded = set((LOCAL / "loaded-modules.txt").read_text(encoding="utf-8").splitlines())
    graph = json.loads((AUDIT / "module-dependency-graph.json").read_text(encoding="utf-8"))
    historical = [
        entry for entry in graph["modules"]
        if entry["module"].split(".", 1)[0] in {"LSV", "FixedPointTheorems"}
    ]
    expected = read_declarations(AUDIT / "public-declaration-baseline.tsv")
    current = read_declarations(LOCAL / "public-declaration-baseline.tsv")
    renames = read_declaration_renames()
    with (LOCAL / "public-unscoped-types.tsv").open(encoding="utf-8", newline="") as file:
        normalized = {row["name"]: row["type_fingerprint"] for row in csv.DictReader(file, delimiter="\t")}
    issues = []
    for entry in historical:
        module = entry["module"]
        if module not in loaded:
            issues.append(f"Historical import missing from the Lean environment: {module}")
        if not (ROOT / entry["file"]).is_file():
            issues.append(f"Historical source path missing: {entry['file']}")
    for name, old in expected.items():
        current_name = renames[name]["current"] if name in renames else name
        if current_name not in current:
            issues.append(f"Public declaration missing: {name} (expected {current_name})")
            continue
        if name in renames:
            # Namespace changes affect Lean's generated binder scopes. Preserve
            # every binder name and annotation using the pinned unscoped type.
            actual = {**current[current_name], "type_fingerprint": normalized[current_name]}
            wanted = {**old, "type_fingerprint": renames[name]["type_fingerprint"]}
        else:
            actual, wanted = current[current_name], old
        changed = [field for field, value in wanted.items() if actual[field] != value]
        if changed:
            issues.append(f"Public declaration changed: {name} ({', '.join(changed)})")
    if issues:
        print("\n".join(issues), file=sys.stderr)
        return 1
    print(f"Matched {len(expected)} public declarations and {len(historical)} historical modules.")
    print(f"Audited {len(current)} current public declarations.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
