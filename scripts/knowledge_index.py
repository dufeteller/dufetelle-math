#!/usr/bin/env python3
"""Build a local knowledge index from a current compiled inventory and the registry."""

import argparse
from collections import defaultdict
from contextlib import closing
import hashlib
import json
from pathlib import Path
import re
import sqlite3
import subprocess
import tempfile

from analyze_library import topo_order
from check_architecture import area
from library_inventory import OUT, ROOT, deterministic_archive, json_line, json_rows, project_sources, source_digest

REGISTRY = ROOT / "science/registry.json"
INDEX = ROOT / "verification/local/knowledge"
ARCHITECTURE = ROOT / "verification/architecture.json"


def tokenize(value: str) -> list[str]:
    spaced = re.sub(r"(?<=[a-z0-9])(?=[A-Z])", " ", value)
    return re.findall(r"[^\W_]+", spaced.casefold())


def read_registry() -> dict:
    document = json.loads(REGISTRY.read_text(encoding="utf-8"))
    results = document["results"]
    ids = {row["id"] for row in results}
    if document["schema"] != 1 or len(ids) != len(results):
        raise ValueError("Malformed registry or repeated scientific ID")
    names = {row["name"] for row in results}
    if len(names) != len(results):
        raise ValueError("Two scientific IDs refer to the same primary declaration")
    for row in results:
        if not re.fullmatch(r"dfm\.[a-z-]+\.[a-z0-9-]+", row["id"]):
            raise ValueError(f"Invalid permanent identifier {row['id']}")
        if row["tier"] not in "ABCD" or row["status"] not in ("certified", "conditional"):
            raise ValueError(f"Unknown tier or certification state in {row['id']}")
        if row.get("kind", "theorem") not in ("theorem", "definition"):
            raise ValueError(f"Unknown declaration kind in {row['id']}")
        if set(row["related"]) - ids:
            raise ValueError(f"Unknown related result in {row['id']}")
        for key in ("title", "hypotheses", "conclusion", "proof", "limits"):
            if not row[key].strip():
                raise ValueError(f"Missing {key} in {row['id']}")
        if "example" in row:
            example = (ROOT / row["example"]).resolve()
            if not example.is_relative_to(ROOT / "Examples") or not example.is_file():
                raise ValueError(f"Missing compiled example in {row['id']}")
    for question in document["open_questions"]:
        if {"name", "signature", "import_module"} & question.keys() or set(question["related"]) - ids:
            raise ValueError("An open question was presented as a Lean declaration")
    return document


def verify_registry(registry: dict, declarations: dict) -> None:
    for row in registry["results"]:
        name = row["name"]
        info = declarations.get(name)
        expected = row.get("kind", "theorem")
        if not info or info["kind"] != expected or info["visibility"] != "public":
            raise ValueError(f"Missing public {expected} {name}")
        if info["module"] != row["import_module"]:
            raise ValueError(f"Wrong registry import for {name}: actual owner is {info['module']}")


def verify_imports(registry: dict) -> None:
    grouped = defaultdict(list)
    for row in registry["results"]:
        grouped[row["import_module"]].append(row["name"])
    for module, names in sorted(grouped.items()):
        code = f"import {module}\n" + "".join(f"#check @{name}\n" for name in sorted(names))
        result = subprocess.run(["lake", "env", "lean", "--stdin"], input=code, cwd=ROOT,
                                text=True, capture_output=True, check=False)
        if result.returncode:
            raise ValueError(f"Import {module} failed:\n{result.stdout}{result.stderr}")
    print(f"Checked {sum(map(len, grouped.values()))} declarations in {len(grouped)} separate imports.")


def domain_and_tier(row: dict, entry: dict | None, table: dict) -> tuple[str, str, str]:
    if entry:
        return entry["domain"], entry["tier"], "registry"
    module = row["module"]
    domains = {
        "LSV.StrongExistence": "stochastic-differential-equations",
        "LSV.Periodic": "partial-differential-equations",
        "LSV.Scalar": "stochastic-differential-equations",
        "LSV.Probability": "probability",
        "LSV.Analysis": "analysis",
        "LSV.Time": "analysis",
        "LSV.Calibration": "mathematical-finance",
        "LSV.Heston": "mathematical-finance",
        "LSV.Interval": "mathematical-finance",
        "LSV.PositiveFactor": "mathematical-finance",
    }
    for prefix, domain in domains.items():
        if module == prefix or module.startswith(prefix + "."):
            return domain, "D" if row["visibility"] != "public" else "C", "default"
    found = area(module, table)
    if found == "equations":
        domain = ("partial-differential-equations" if ".PartialDifferentialEquations" in module
                  else "stochastic-differential-equations")
    else:
        domain = {"historical-lsv": "mathematical-finance", "finance": "mathematical-finance",
                  "vendored-fixed-point": "analysis", "foundation-entry": "analysis",
                  "library-entry": "infrastructure", "verification": "infrastructure"}.get(found, found)
    return domain, "D" if row["visibility"] != "public" else "C", "default"


def closure_sizes(modules: dict) -> dict[str, int]:
    graph = {module: {ref["module"] for ref in row["imports"] if ref["module"] in modules}
             for module, row in modules.items()}
    closure = {}
    order, _ = topo_order(graph)
    for module in order:
        targets = graph[module]
        closure[module] = targets.union(*(closure[target] for target in targets))
    return {module: len(dependencies) for module, dependencies in closure.items()}


def build(inventory: Path, destination: Path, *, check_imports: bool) -> dict:
    sources = project_sources()
    current = json.loads((inventory / "summary.json").read_text())
    if source_digest(sources) != current["source_sha256"]:
        raise ValueError("The compiled inventory is stale. Run scripts/library_inventory.py.")
    registry = read_registry()
    entries = {entry["name"]: entry for entry in registry["results"]}
    declarations = {row["name"]: row for row in json_rows(inventory / "declarations.jsonl.gz")}
    modules = {row["module"]: row for row in json_rows(inventory / "modules.jsonl.gz")}
    validate_locations(declarations, sources)
    verify_registry(registry, declarations)
    if check_imports:
        verify_imports(registry)
    policy = json.loads(ARCHITECTURE.read_text(encoding="utf-8"))["module_areas"]
    costs = closure_sizes(modules)
    reverse = defaultdict(lambda: defaultdict(set))
    destination.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="dufetelle-index-", dir=destination.parent) as temp:
        staging = Path(temp)
        with closing(sqlite3.connect(staging / "search.sqlite3")) as db, db:
            db.executescript("""
                CREATE TABLE declarations (
                    name TEXT PRIMARY KEY, scientific_id TEXT UNIQUE,
                    domain TEXT NOT NULL, visibility TEXT NOT NULL, data TEXT NOT NULL
                ) WITHOUT ROWID;
                CREATE VIRTUAL TABLE search USING fts5(
                    name UNINDEXED, heading, keywords, prose, signature, tokenize='unicode61'
                );
                CREATE TABLE reverse_dependencies (
                    target TEXT PRIMARY KEY, data TEXT NOT NULL
                ) WITHOUT ROWID;
            """)
            def add_declarations():
                for name, row in sorted(declarations.items()):
                    entry = entries.get(name)
                    domain, tier, basis = domain_and_tier(row, entry, policy)
                    loc = row["location"]
                    indexed = {
                        **row, "domain": domain, "tier": tier, "classification_basis": basis,
                        "scientific_id": entry["id"] if entry else None,
                        "sufficient_import": row["module"] if row["visibility"] == "public" else None,
                        "source": (sources[row["module"]].relative_to(ROOT).as_posix()
                                   + (f":{loc['line']}" if loc else "")),
                        "project_import_closure": costs[row["module"]],
                        "api": ("internal" if row["visibility"] != "public"
                                else "recommended" if entry else "compatible"),
                        "status": entry["status"] if entry else "kernel_checked",
                    }
                    if entry:
                        indexed["keywords"] = entry["keywords"]
                    if loc is None:
                        indexed["source_location_precision"] = "module"
                    for edge, key in (("statement", "type_dependencies"), ("proof", "value_dependencies")):
                        for dependency in row[key] or ():
                            reverse[dependency][edge].add(name)
                    title = entry["title"] if entry else ""
                    tags = " ".join(entry["keywords"]) if entry else ""
                    prose = " ".join(entry[field] for field in ("hypotheses", "conclusion", "proof")
                                     ) if entry else (row["doc"] or "")
                    text = json_line(indexed).decode().rstrip("\n")
                    db.execute("INSERT INTO declarations VALUES (?, ?, ?, ?, ?)",
                               (name, indexed["scientific_id"], domain, row["visibility"], text))
                    db.execute("INSERT INTO search VALUES (?, ?, ?, ?, ?)", (
                        name, " ".join(tokenize(f"{name} {title}")), " ".join(tokenize(tags)),
                        " ".join(tokenize(prose)), " ".join(tokenize(row["signature"])),
                    ))
                    yield indexed
            deterministic_archive(staging / "declarations.jsonl.gz", add_declarations())

            def add_reverse():
                for name, kinds in sorted(reverse.items()):
                    row = {"name": name, **{kind: sorted(refs) for kind, refs in kinds.items()}}
                    db.execute("INSERT INTO reverse_dependencies VALUES (?, ?)",
                               (name, json_line(row).decode().rstrip("\n")))
                    yield row
            deterministic_archive(staging / "reverse-dependencies.jsonl.gz", add_reverse())
        stat = {
            "schema": 1, "source_sha256": current["source_sha256"],
            "lean": current["lean"], "mathlib": current["mathlib"],
            "declarations": len(declarations), "registry_results": len(entries),
            "module_count": len(modules), "registry_sha256": sha256(REGISTRY),
            "implementation_sha256": index_configuration(),
            "normalized_artifacts": {
                path.name: sha256(path) for path in sorted(staging.glob("*.jsonl.gz"))},
        }
        for item in staging.iterdir():
            item.replace(destination / item.name)
        (destination / "manifest.json").write_bytes(json_line(stat))
    return stat


def validate_locations(declarations: dict, sources: dict) -> None:
    lengths = {}
    for row in declarations.values():
        module = row["module"]
        loc = row["location"]
        if loc is not None:
            if module not in lengths:
                lengths[module] = len(sources[module].read_text(encoding="utf-8").splitlines())
            if not 1 <= loc["line"] <= loc["end_line"] <= lengths[module]:
                raise ValueError(f"Invalid source range for {row['name']} in {module}: {loc}")


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def index_configuration() -> str:
    parts = [ROOT / "scripts/LibraryInventory.lean", ROOT / "scripts/library_inventory.py",
             Path(__file__).resolve(), ARCHITECTURE]
    return hashlib.sha256("".join(sha256(path) for path in parts).encode()).hexdigest()


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--inventory", type=Path, default=OUT)
    parser.add_argument("--out", type=Path, default=INDEX)
    parser.add_argument("--check-imports", action="store_true")
    args = parser.parse_args()
    print(json.dumps(build(args.inventory, args.out, check_imports=args.check_imports), indent=2))


if __name__ == "__main__":
    main()
