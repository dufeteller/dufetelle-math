#!/usr/bin/env python3
"""Join elaborated declarations, reference edges, and scientific catalogue evidence."""

from collections import Counter, defaultdict
import csv
import gzip
import json

from check_public_baseline import LOCAL, ROOT, read_declarations


def load_json(name):
    return json.loads((ROOT / name).read_text(encoding="utf-8"))


def local_closure(roots, edges, kinds):
    seen = set()
    pending = list(roots)
    while pending:
        name = pending.pop()
        if name in seen:
            continue
        seen.add(name)
        for kind in kinds:
            pending.extend(edges[kind].get(name, ()))
    return seen


def main():
    with gzip.open(LOCAL / "declaration-nodes.csv.gz", "rt", encoding="utf-8", newline="") as file:
        nodes = {row["declaration"]: row for row in csv.DictReader(file)}
    project_axioms = sorted(name for name, row in nodes.items() if row["kind"] == "axiom")
    if project_axioms:
        raise ValueError(f"Project axioms in the elaborated graph: {', '.join(project_axioms)}")
    exported = read_declarations(LOCAL / "public-declaration-baseline.tsv")
    public = {name for name, row in nodes.items() if row["visibility"] == "public"}
    if public != exported.keys():
        raise ValueError("The public signature inventory and declaration graph disagree")

    with (ROOT / "FORMALIZED_DECLARATIONS.csv").open(encoding="utf-8", newline="") as file:
        sources = {(row["module"], row["qualified_name"]): row for row in csv.DictReader(file)}
    public_sources = {
        name: (module, name)
        for (module, name), row in sources.items() if row["visibility"] == "public"
    }
    selection = load_json("FORMALIZED_RESULTS_SELECTION.json")
    representatives = load_json("FORMALIZED_RESULTS_AUDIT.json")["theorems"]
    catalogue = {}
    module_domains = defaultdict(set)
    families = []
    current_modules = {node["module"] for node in nodes.values()}
    for family in selection:
        names = []
        for _ in family["names"]:
            representative = representatives[len(catalogue)]
            name = representative["name"]
            if name not in nodes or name in catalogue:
                raise ValueError(f"Missing or duplicate catalogue declaration: {name}")
            domain = family["group"]
            catalogue[name] = {"domain": domain, "scope": family["scope"], "family": family["title"]}
            module_domains[nodes[name]["module"]].add(domain)
            names.append(name)
        families.append((family, names))
    if len(catalogue) != len(representatives):
        raise ValueError("Scientific catalogue and audit representative counts differ")

    mathlib_matches = defaultdict(list)
    with (LOCAL / "mathlib-statement-matches.tsv").open(encoding="utf-8", newline="") as file:
        for row in csv.DictReader(file, delimiter="\t"):
            if row["declaration"] not in public:
                raise ValueError(f"Mathlib statement match has an unknown project declaration: {row}")
            mathlib_matches[row["declaration"]].append(row["mathlib_declaration"])

    signatures = defaultdict(list)
    for name, signature in exported.items():
        key = (signature["kind"], signature["universe_parameters"], signature["type_fingerprint"])
        signatures[key].append(name)
    exact_type_candidates = {
        name: [other for other in group if other != name]
        for group in signatures.values() if len(group) > 1
        for name in group
    }

    references = defaultdict(Counter)
    users = Counter()
    imported_references = Counter()
    local_edges = {kind: defaultdict(set) for kind in ("type", "value")}
    representative_modules = defaultdict(set)
    with gzip.open(LOCAL / "declaration-dependencies.csv.gz", "rt", encoding="utf-8", newline="") as file:
        for row in csv.DictReader(file):
            name, target, kind = row["declaration"], row["dependency"], row["dependency_kind"]
            if name not in nodes or kind not in {"type", "value"}:
                raise ValueError(f"Invalid graph edge originating at {name}")
            if target == "sorryAx":
                raise ValueError(f"{name} references sorryAx in its elaborated {kind}")
            references[name][kind] += 1
            if target in nodes:
                users[target, kind] += 1
                local_edges[kind][name].add(target)
            if name in catalogue:
                representative_modules[name, kind].add(row["dependency_module"])
            if row["dependency_module"] not in current_modules:
                imported_references[name] += 1

    covered = set()
    domain_counts = Counter()
    visibility = Counter()
    output = LOCAL / "declaration-inventory.jsonl.gz"
    with gzip.open(output, "wt", encoding="utf-8") as file:
        for name, row in nodes.items():
            source_key = (row["module"], row["user_name"])
            if row["visibility"] == "public":
                source_key = public_sources.get(name, source_key)
            source = sources.get(source_key)
            if source:
                covered.add(source_key)
            reviewed = catalogue.get(name)
            domains = sorted(module_domains[row["module"]])
            if row["module"].split(".", 1)[0] == "FixedPointTheorems":
                domains = ["Fixed-point theorems"]
            if reviewed:
                domain_counts[reviewed["domain"]] += 1
            visibility[row["visibility"]] += 1
            entry = {
                **row,
                "value_available": row["value_available"] == "true",
                "historical_source": {"file": source["file"], "line": int(source["line"])} if source else None,
                "catalogue": reviewed,
                "module_domain_candidates": domains,
                "public_signature": exported.get(name),
                "type_references": references[name]["type"],
                "value_references": references[name]["value"],
                "references_outside_library": imported_references[name],
                "local_type_uses": users[name, "type"],
                "local_value_uses": users[name, "value"],
                "same_type_fingerprint_candidates": exact_type_candidates.get(name, []),
                "same_statement_mathlib_matches": mathlib_matches.get(name, []),
            }
            file.write(json.dumps(entry, ensure_ascii=False) + "\n")

    family_reports = []
    for family, names in families:
        type_closure = local_closure(names, local_edges, ("type",))
        full_closure = local_closure(names, local_edges, ("type", "value"))
        family_reports.append({
            "family": family["title"],
            "domain": family["group"],
            "scope": family["scope"],
            "limitations": family["limits"],
            "representatives": [
                {
                    "name": name,
                    "module": nodes[name]["module"],
                    "direct_type_modules": sorted(representative_modules[name, "type"]),
                    "direct_value_modules": sorted(representative_modules[name, "value"]),
                    "local_type_uses": users[name, "type"],
                    "local_value_uses": users[name, "value"],
                    "same_statement_mathlib_matches": mathlib_matches.get(name, []),
                }
                for name in names
            ],
            "local_signature_closure_size": len(type_closure),
            "local_signature_modules": sorted({nodes[name]["module"] for name in type_closure}),
            "local_type_and_value_closure_size": len(full_closure),
            "local_type_and_value_modules": sorted({nodes[name]["module"] for name in full_closure}),
        })
    (LOCAL / "catalogue-dependencies.json").write_text(
        json.dumps(
            {
                "scope": "Closure of the elaborated graph restricted to project declarations, including roots.",
                "families": family_reports,
            },
            indent=2,
            ensure_ascii=False,
        ) + "\n",
        encoding="utf-8",
    )

    summary = {
        "declarations": len(nodes),
        "visibility": visibility,
        "project_axioms": project_axioms,
        "direct_sorry_axiom_references": 0,
        "historical_index_entries_resolved": len(covered),
        "historical_index_entries_unresolved": sorted(set(sources) - covered),
        "catalogued_declarations_by_domain": domain_counts,
        "catalogue_dependency_families": len(family_reports),
        "declarations_with_structural_mathlib_matches": len(mathlib_matches),
        "declarations_with_equal_type_fingerprint_candidates": len(exact_type_candidates),
        "limitations": [
            "Reference and use counts are direct; type and value count independently.",
            "A missing imported value gives no proof-reference evidence for that declaration.",
            "Module domain candidates are inferred from catalogue entries or fixed-point provenance.",
            "Equal type fingerprints nominate a comparison; equivalence and redundancy require review.",
            "Mathlib matches are alpha-equivalent theorem types with the same universe-parameter names.",
            "The Mathlib search covers imported public theorem statements; a missing match does not establish novelty.",
            "The inventory does not establish mathematical generality for uncatalogued declarations.",
        ],
    }
    (LOCAL / "declaration-inventory-summary.json").write_text(
        json.dumps(summary, indent=2, ensure_ascii=False) + "\n", encoding="utf-8"
    )
    print(f"Indexed {len(nodes)} elaborated declarations with {len(covered)} historical source locations.")


if __name__ == "__main__":
    main()
