#!/usr/bin/env python3
"""Run the preregistered deterministic retrieval and Lean proof benchmark."""

import argparse
from contextlib import closing
import csv
import json
from pathlib import Path
import tempfile

from knowledge_index import INDEX, read_registry, tokenize
from library_inventory import ROOT, json_line, read_declaration_renames
from math_search import STOP, check_proof, ensure_current, get, open_index, search

BENCHMARK = ROOT / "AI/Benchmarks"


def classic_documents() -> list[tuple[str, set, set]]:
    with (ROOT / "FORMALIZED_DECLARATIONS.csv").open(newline="", encoding="utf-8") as file:
        return [
            (row["qualified_name"], set(tokenize(row["qualified_name"])),
             set(tokenize(row["statement_excerpt"])))
            for row in csv.DictReader(file) if row["visibility"] == "public"
        ]


def classic_search(documents: list, question: str, k: int) -> list:
    terms = set(tokenize(question)) - STOP
    scored = [(3 * len(terms & title) + len(terms & statement), name)
              for name, title, statement in documents]
    return [name for score, name in sorted(scored, key=lambda match: (-match[0], match[1]))[:k] if score]


def proof_fixtures() -> dict:
    positives = [BENCHMARK / filename for filename in ("ZeroBudget.lean", "RestartedLaw.lean")]
    negatives = {
        "missing_hypothesis": "import Lean\nexample (P : Prop) : P := by assumption\n",
        "anonymous_hole": "import Lean\nexample : False := by\n  " + "sorry" + "\n",
        "new_axiom": "import Lean\naxiom unverifiedResult : False\ntheorem invalid : False := unverifiedResult\n",
    }
    outcomes = {source.stem: check_proof(source, 120)["ok"] for source in positives}
    with tempfile.TemporaryDirectory(prefix="dufetelle-benchmark-") as directory:
        for key, text in negatives.items():
            source = Path(directory) / "Negative.lean"
            source.write_text(text, encoding="utf-8")
            outcomes[key] = not check_proof(source, 120)["ok"]
    if not all(outcomes.values()):
        raise ValueError(f"Proof checker benchmark failed: {outcomes}")
    return outcomes


def evaluate(index: Path) -> dict:
    ensure_current(index)
    fixture = json.loads((BENCHMARK / "retrieval.json").read_text())
    registry = read_registry()
    entries = {entry["id"]: entry for entry in registry["results"]}
    docs = classic_documents()
    former_names = {row["current"]: name for name, row in read_declaration_renames().items()}
    indexed_hits = classic_hits = indexed_bytes = classic_bytes = round_trips = invalid = 0
    cases = []
    limit = fixture["top_k"]
    with closing(open_index(index)) as database:
        for task in fixture["tasks"]:
            expected = entries[task["expected"]]
            name = expected["name"]
            classic_names = {name, former_names.get(name, name)}
            results = search(database, task["query"], task["domain"], limit)
            classic = classic_search(docs, task["query"], limit)
            hits = any(row["name"] == name for row in results)
            classic_hit = bool(classic_names & set(classic))
            indexed_hits += hits
            classic_hits += classic_hit
            indexed_bytes += len(json_line(results))
            classic_bytes += len(json_line(classic))
            for row in results:
                try:
                    declaration = get(database, row["name"])
                    round_trips += bool(declaration["signature"]) and bool(declaration["sufficient_import"])
                except ValueError:
                    invalid += 1
            cases.append({"query": task["query"], "expected": task["expected"], "index_hit": hits,
                          "classic_hit": classic_hit, "index": [row["name"] for row in results],
                          "classic": classic})
    if indexed_hits < fixture["minimum_hits"] or invalid:
        raise ValueError(f"Retrieval acceptance failed: {indexed_hits} hits and {invalid} invalid names")
    if any("name" in row or "signature" in row for row in registry["open_questions"]):
        raise ValueError("An open question was presented as a theorem")
    return {
        "tasks": len(cases), "top_k": limit, "index_hits": indexed_hits, "classic_hits": classic_hits,
        "index_context_utf8_bytes": indexed_bytes, "classic_context_utf8_bytes": classic_bytes,
        "valid_signature_and_import_round_trips": round_trips, "invented_index_names": invalid,
        "proof_and_guard_checks": proof_fixtures(), "cases": cases,
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--index", type=Path, default=INDEX)
    parser.add_argument("--out", type=Path, default=ROOT / "verification/local/knowledge-benchmark.json")
    args = parser.parse_args()
    result = evaluate(args.index)
    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_bytes(json_line(result))
    print(json.dumps({key: value for key, value in result.items() if key != "cases"}, indent=2))


if __name__ == "__main__":
    main()
