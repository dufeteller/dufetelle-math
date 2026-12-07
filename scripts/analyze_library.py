#!/usr/bin/env python3
"""Measure the module graph and nominate interface review candidates."""

from __future__ import annotations

import argparse
from collections import Counter, defaultdict
import json
from pathlib import Path
import statistics

from library_inventory import OUT, ROOT, json_rows, project_sources


def topo_order(edges: dict[str, set[str]]) -> tuple[list[str], dict[str, set[str]]]:
    predecessors = {module: set(targets) for module, targets in edges.items()}
    incoming: dict[str, set[str]] = defaultdict(set)
    for module, targets in edges.items():
        for target in targets:
            incoming[target].add(module)
    order = []
    ready = sorted(module for module, targets in predecessors.items() if not targets)
    while ready:
        module = ready.pop()
        order.append(module)
        for dependent in sorted(incoming[module]):
            predecessors[dependent].remove(module)
            if not predecessors[dependent]:
                ready.append(dependent)
    if len(order) != len(edges):
        raise ValueError(f"Cyclic imports: {sorted(m for m, dependencies in predecessors.items() if dependencies)}")
    return order, incoming


def analyze(snapshot: Path) -> dict:
    paths = project_sources()
    rows = {r["module"]: r for r in json_rows(snapshot / "modules.jsonl.gz")}
    if rows.keys() != paths.keys():
        raise ValueError("The snapshot and configured project modules differ")
    edges = {module: {i["module"] for i in row["imports"] if i["module"] in rows}
             for module, row in rows.items()}
    order, incoming = topo_order(edges)
    roots = Counter((module.split(".")[0], target.split(".")[0])
                    for module, targets in edges.items() for target in targets)
    declarations = Counter(r["module"] for r in json_rows(snapshot / "declarations.jsonl.gz"))
    sizes = {module: len(path.read_text(encoding="utf-8").splitlines()) for module, path in paths.items()}
    closure: dict[str, set[str]] = {}
    for module in order:
        closure[module] = edges[module].union(*(closure[target] for target in edges[module]))
    fingerprints: dict[str, list[str]] = defaultdict(list)
    for row in json_rows(snapshot / "declarations.jsonl.gz"):
        if row["kind"] == "theorem" and row["visibility"] == "public":
            fingerprints[row["type_fingerprint"]].append(row["name"])
    return {
        "module_count": len(rows),
        "internal_import_edges": sum(map(len, edges.values())),
        "acyclic": True,
        "empty_declaration_modules": sorted(rows.keys() - declarations.keys()),
        "modules_without_project_importers": sorted(m for m in rows if not incoming[m]),
        "median_module_lines": statistics.median(sizes.values()),
        "largest_modules": sorted(sizes.items(), key=lambda item: (-item[1], item[0]))[:15],
        "most_imported_modules": sorted(((m, len(incoming[m])) for m in rows),
                                        key=lambda item: (-item[1], item[0]))[:15],
        "cross_root_imports": [{"importer": source, "imported": target, "count": n}
                               for (source, target), n in sorted(roots.items())],
        "theorem_type_review_candidates": sorted(sorted(names) for names in fingerprints.values() if len(names) > 1),
        "lsv_modules_with_no_other_lsv_module_in_the_import_closure":
            sorted(m for m in rows if m.startswith("LSV.") and not any(
                   t == "LSV" or t.startswith("LSV.") for t in closure[m])),
        "notes": [
            "Type fingerprints nominate candidates for review and do not authorize a rewrite.",
            "Import counts describe recorded Lean module edges rather than mathematical generality.",
            "Module lines measure source volume, including comments and whitespace.",
        ],
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--inventory", type=Path, default=OUT)
    parser.add_argument("--output", type=Path, default=ROOT / "verification/local/library-architecture.json")
    args = parser.parse_args()
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(analyze(args.inventory), ensure_ascii=False, indent=2) + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()
