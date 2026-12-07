#!/usr/bin/env python3
"""Check owned module imports against the documented architectural rules."""

import argparse
import json
from pathlib import Path

from analyze_library import topo_order
from library_inventory import OUT, ROOT, json_rows, project_sources


def area(module: str, table: dict[str, str]) -> str:
    pieces = module.split(".")
    for count in range(len(pieces), 0, -1):
        prefix = ".".join(pieces[:count])
        if prefix == "DufetelleMath" and count != len(pieces):
            break
        if prefix in table:
            return table[prefix]
    raise ValueError(f"No architectural area for module {module}")


def check_relocations(graph: dict[str, set[str]]) -> None:
    manifest = json.loads((ROOT / "verification/module-relocations.json").read_text(encoding="utf-8"))
    if manifest["schema"] != 1:
        raise ValueError("Unsupported module relocation schema")
    seen = set()
    for entry in manifest["modules"]:
        old, new = entry["historical"], entry["canonical"]
        if old in seen or old == new:
            raise ValueError(f"Invalid relocation for {old}")
        if new not in graph.get(old, set()):
            raise ValueError(f"Historical module {old} does not import {new}")
        seen.add(old)


def check(inventory: Path, policy: dict) -> int:
    if policy["schema"] != 1:
        raise ValueError("Unsupported architecture policy schema")
    modules = set(project_sources())
    rows = {r["module"]: r for r in json_rows(inventory / "modules.jsonl.gz")}
    if rows.keys() != modules:
        raise ValueError("Architectural checks require an inventory of every project module")
    areas = {module: area(module, policy["module_areas"]) for module in modules}
    rules = {source: set(targets) for source, targets in policy["allowed_imports"].items()}
    defined = set(rules)
    if any(value not in defined for value in policy["module_areas"].values()) or any(
        targets - defined for targets in rules.values()
    ):
        raise ValueError("The architecture policy refers to an undefined area")
    external = set(policy["external_roots"])
    graph = {}
    errors = []
    for module, row in sorted(rows.items()):
        targets = {entry["module"] for entry in row["imports"]}
        graph[module] = targets & modules
        for target in sorted(targets):
            if target in modules:
                if areas[target] not in rules[areas[module]]:
                    errors.append(f"{module} [{areas[module]}] imports {target} [{areas[target]}]")
            elif target.split(".", 1)[0] not in external:
                errors.append(f"{module} imports an unclassified external module {target}")
    topo_order(graph)
    if errors:
        raise ValueError("Disallowed imports:\n" + "\n".join(errors))
    check_relocations(graph)
    return sum(map(len, graph.values()))


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--inventory", type=Path, default=OUT)
    args = parser.parse_args()
    policy = json.loads((ROOT / "verification/architecture.json").read_text(encoding="utf-8"))
    count = check(args.inventory, policy)
    print(f"Checked {count} internal import edges. The compiled project graph is acyclic.")


if __name__ == "__main__":
    main()
