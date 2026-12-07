#!/usr/bin/env python3
"""Generate a reproducible static inventory and module import graph.

This reports source-level imports and the checked-in declaration index. It does
not claim to recover Lean's elaborated declaration dependency graph; use Lean
environment tooling for that.
"""

from __future__ import annotations

import argparse
import csv
import json
import subprocess
import sys
from collections import Counter
from pathlib import Path

def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--output", type=Path, default=Path("verification/local/source-audit"))
    args = parser.parse_args()
    root = Path(__file__).resolve().parents[1]
    output = args.output if args.output.is_absolute() else root / args.output
    output.mkdir(parents=True, exist_ok=True)

    lean_files = sorted(root.rglob("*.lean"))
    module_files: dict[str, str] = {}
    for path in lean_files:
        rel = path.relative_to(root)
        if rel.as_posix() == "docbuild/FullDocumentation.lean" or any(
            part in {".lake", "mathlib"} for part in rel.parts
        ):
            continue
        module = ".".join(rel.with_suffix("").parts)
        module_files[module] = rel.as_posix()
    parsed_imports = json.loads(subprocess.check_output(
        ["lean", "--run", "scripts/ReadLeanImports.lean"],
        input=json.dumps(list(module_files.values())),
        text=True,
        cwd=root,
    ))
    if len(parsed_imports) != len(module_files):
        sys.exit("Lean import parser returned an incomplete module list.")
    imports = {
        module: sorted(set(dependencies))
        for module, dependencies in zip(module_files, parsed_imports)
    }

    known = set(module_files)
    edges = []
    external = Counter()
    for module, dependencies in sorted(imports.items()):
        for dependency in dependencies:
            local = dependency in known
            edges.append({"module": module, "imports": dependency,
                          "kind": "local" if local else "external"})
            if not local:
                external[dependency.split(".", 1)[0]] += 1

    # Kahn's algorithm checks cycles using only imports that resolve to source
    # files in this checkout. Unresolved imports are external dependencies.
    dependents: dict[str, list[str]] = {module: [] for module in known}
    remaining = {module: 0 for module in known}
    for module, dependencies in imports.items():
        for dependency in dependencies:
            if dependency in known:
                remaining[module] += 1
                dependents[dependency].append(module)
    ready = [module for module, count in remaining.items() if count == 0]
    topological_order = []
    while ready:
        module = ready.pop()
        topological_order.append(module)
        for dependent in dependents[module]:
            remaining[dependent] -= 1
            if remaining[dependent] == 0:
                ready.append(dependent)
    cyclic_modules = sorted(known - set(topological_order))

    pending = [module for module in known if module.split(".", 1)[0] == "Foundations"]
    foundation_closure = set()
    while pending:
        module = pending.pop()
        if module not in known or module in foundation_closure:
            continue
        foundation_closure.add(module)
        pending.extend(imports[module])
    application_dependencies = sorted(
        module for module in foundation_closure if module.split(".", 1)[0] == "LSV"
    )

    declarations_path = root / "FORMALIZED_DECLARATIONS.csv"
    declaration_count = 0
    visibility = Counter()
    declarations_by_module = Counter()
    if declarations_path.exists():
        with declarations_path.open(encoding="utf-8", newline="") as f:
            for row in csv.DictReader(f):
                declaration_count += 1
                visibility[row.get("visibility", "unknown")] += 1
                declarations_by_module[row.get("module", "unknown")] += 1

    commit = subprocess.check_output(
        ["git", "-C", str(root), "rev-parse", "HEAD"], text=True
    ).strip()
    graph = {
        "generated_from_commit": commit,
        "scope": "Source-level Lean imports; not an elaborated declaration graph.",
        "module_count": len(module_files),
        "edge_count": len(edges),
        "local_edge_count": sum(edge["kind"] == "local" for edge in edges),
        "external_edge_count": sum(edge["kind"] == "external" for edge in edges),
        "cycle_check": {
            "method": "Kahn topological sort over source-resolved import edges",
            "acyclic": not cyclic_modules,
            "cycle_residual_modules": cyclic_modules,
        },
        "modules": [
            {"module": module, "file": module_files[module],
             "imports": imports[module],
             "indexed_declarations": declarations_by_module[module]}
            for module in sorted(module_files)
        ],
        "edges": edges,
    }
    summary = {
        "generated_from_commit": commit,
        "lean_files": len(module_files),
        "all_lean_files_seen_including_dependencies": len(lean_files),
        "source_modules": len(module_files),
        "indexed_declarations": declaration_count,
        "visibility_counts_in_index": dict(sorted(visibility.items())),
        "import_edges": graph["edge_count"],
        "local_import_edges": graph["local_edge_count"],
        "external_import_edges": graph["external_edge_count"],
        "source_import_graph_acyclic": not cyclic_modules,
        "foundations_lsv_imports": application_dependencies,
        "modules_in_cycle_residual": cyclic_modules,
        "external_import_roots": dict(sorted(external.items())),
        "modules_with_most_direct_imports": [
            {"module": module, "direct_imports": len(dependencies)}
            for module, dependencies in sorted(
                imports.items(), key=lambda item: (-len(item[1]), item[0])
            )[:15]
        ],
        "limitations": [
            "Declaration count and visibility come from the checked-in CSV snapshot.",
            "Import edges come from Lean's parsed headers and exclude implicit and transitive imports.",
            "Declaration-level uses and elaborated types require Lean environment inspection.",
            "This report makes no mathematical correctness or novelty claim.",
        ],
    }
    (output / "module-dependency-graph.json").write_text(
        json.dumps(graph, indent=2) + "\n", encoding="utf-8"
    )
    (output / "inventory-summary.json").write_text(
        json.dumps(summary, indent=2) + "\n", encoding="utf-8"
    )
    print(json.dumps(summary, indent=2))
    if cyclic_modules:
        sys.exit("Source import cycle detected; see cycle_residual_modules in the audit.")
    if application_dependencies:
        sys.exit("Foundations imports LSV; see foundations_lsv_imports in the audit.")


if __name__ == "__main__":
    main()
