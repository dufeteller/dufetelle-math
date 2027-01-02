#!/usr/bin/env python3
"""Check the publication manifest, scientific cards and focused imports."""

from collections import Counter
import csv

from knowledge_index import read_registry
from library_inventory import ROOT


def main():
    guide = "docs/RECALIBRATION.md"
    entries = {row["id"]: row for row in read_registry()["results"] if row.get("guide") == guide}
    manifest = ROOT / "docs/RECALIBRATION_RESULTS.tsv"
    with manifest.open(encoding="utf-8", newline="") as stream:
        rows = list(csv.DictReader(stream, delimiter="\t"))
    if len(rows) != 580 or len(entries) != 580 or set(entries) != {r["id"] for r in rows}:
        raise ValueError("The recalibration manifest must list each of the 580 scientific IDs once")
    if Counter(r["kind"] for r in rows) != {"theorem": 572, "definition": 8}:
        raise ValueError("Unexpected recalibration declaration kinds")
    for row in rows:
        card = entries[row["id"]]
        for field in ("name", "title", "tier", "import_module", "kind"):
            if row[field] != card.get(field, "theorem"):
                raise ValueError(f"{card['id']}: inconsistent {field}")
        if card["status"] != "certified":
            raise ValueError(f"Missing certification for {card['id']}")
    path = ROOT / "DufetelleMath/MathematicalFinance/Recalibration.lean"
    imports = [line.removeprefix("import ") for line in path.read_text(encoding="utf-8").splitlines()
               if line.startswith("import ")]
    expected = {r["import_module"] for r in rows}
    if len(imports) != 527 or len(expected) != 527 or set(imports) != expected:
        raise ValueError("The recalibration import list differs from the publication manifest")
    print(f"Matched {len(entries)} registered recalibration results in {len(imports)} modules.")


if __name__ == "__main__":
    main()
