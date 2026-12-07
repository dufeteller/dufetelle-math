#!/usr/bin/env python3
"""Check that each protected scientific ID still denotes its original Lean statement."""

import argparse
import json
from pathlib import Path

from knowledge_index import read_registry
from library_inventory import OUT, ROOT, json_rows

LOCK = ROOT / "verification/baselines/scientific-ids.json"


def check(inventory: Path) -> int:
    lock = json.loads(LOCK.read_text(encoding="utf-8"))
    locked = {row["id"]: row for row in lock["results"]}
    if lock["schema"] != 1 or len(locked) != len(lock["results"]) or not locked:
        raise ValueError("Malformed permanent scientific ID contract")
    registry = {row["id"]: row for row in read_registry()["results"]}
    slots = {row["name"]: row["type_fingerprint"]
             for row in json_rows(inventory / "declarations.jsonl.gz")}
    for id_, source in locked.items():
        name = registry.get(id_, {}).get("name")
        if not name or slots.get(name) != source["type_fingerprint"]:
            raise ValueError(f"{id_} no longer denotes the statement of {source['baseline_name']}")
    return len(locked)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--inventory", type=Path, default=OUT)
    args = parser.parse_args()
    print(f"Matched {check(args.inventory)} permanent scientific IDs.")


if __name__ == "__main__":
    main()
