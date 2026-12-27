#!/usr/bin/env python3
"""Check V13 locators against the supplied PDF and export explicit inventory links."""

import argparse
from collections import defaultdict
import csv
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parents[1]
DIGEST = "d0306764d485a184200512981cf08f6f02e5390abb912dcb35db3d1175ceb188"
HEADING = re.compile(
    r"(?m)^[ \t]*(Théorème|Proposition|Corollaire|Lemme)\s+(?:√\s*)?([A-Z0-9]+\.\d+)\b"
)
TAG = re.compile(r"\((\d{1,2}(?:\.\d+)?)\)\s*$")


def records(suffix):
    path = ROOT / "docs" / f"RECALIBRATION_V13_{suffix}.tsv"
    with path.open(encoding="utf-8", newline="") as stream:
        for i, row in enumerate(csv.DictReader(stream, delimiter="\t"), 2):
            if None in row or not all(row.values()):
                raise ValueError(f"{path.name}:{i} incomplete record")
            yield row


def add_unique(index, key, value):
    if key in index:
        raise ValueError(f"Duplicate locator {key}")
    index[key] = value


def reference_graph(rows, extra):
    """Distinguish a prose reference containing a comma from a list of labels."""
    labels = {}
    refs = defaultdict(list)
    for i, row in enumerate(rows, 2):
        if row["label"] != "—":
            add_unique(labels, row["label"], i)
        if row["type"] != "section":
            refs[row["référence"]].append(i)
    targets = {key: lines[0] for key, lines in refs.items() if len(lines) == 1}
    targets.update(labels)
    edges = []
    for i, row in enumerate(rows, 2):
        rest = row["dépendances explicites"]
        if rest == "—":
            continue
        while rest:
            keys = [k for k in targets if rest == k or rest.startswith((k + ", ", k + "; "))]
            if not keys:
                raise ValueError(f"Line {i} has an unresolved or ambiguous reference {rest}")
            key = max(keys, key=len)
            edges.append({"line": i, "target": targets[key], "reference": key})
            rest = rest[len(key):].lstrip(";, ")
    for row in extra:
        if row["rattachement"] not in targets:
            raise ValueError(f"Unresolved parent for {row['référence']}")
    return edges


def scan(pdf):
    if sha256(pdf.read_bytes()).hexdigest() != DIGEST:
        raise ValueError("This audit is specific to Recalibration LSV V13")
    text = subprocess.check_output(
        ["pdftotext", "-layout", str(pdf.resolve()), "-"], encoding="utf-8"
    )
    pages = text.rstrip("\f\n").split("\f")
    if len(pages) != 191:
        raise ValueError(f"Unexpected page count {len(pages)}")
    heads = {}
    tags = {}
    for page, body in enumerate(pages, 1):
        for kind, ref in HEADING.findall(body):
            add_unique(heads, (kind.lower(), ref), page)
        for line in body.splitlines():
            match = TAG.search(line)
            if not match:
                continue
            # Exclude running prose and complexity estimates. Two long displays
            # have only one blank immediately after their final full stop.
            left = line[:match.start()]
            if left.endswith(("  ", ". ")):
                add_unique(tags, match[1], page)
    return heads, tags


def verify(pdf, graph=None):
    rows = list(records("INVENTORY"))
    extra = list(records("COMPLEMENTS"))
    sections = [r["section"] for r in rows if r["type"] == "section"]
    if sections != [str(i) for i in range(1, 59)] + ["A"]:
        raise ValueError("The section sequence must cover 1–58 and appendix A")
    edges = reference_graph(rows, extra)
    heads, tags = scan(pdf)
    expected_heads = {}
    expected_tags = {}
    for row in rows + extra:
        ref, kind = row["référence"], row["type"]
        if kind in {"lemme", "proposition", "théorème", "corollaire"} and re.fullmatch(
                r"[A-Z0-9]+\.\d+", ref):
            add_unique(expected_heads, (kind, ref), int(row["page"]))
        if row.get("label", "").startswith("eq:") or re.fullmatch(r"\(\d+\.\d+\)", ref):
            add_unique(expected_tags, ref.strip("()"), int(row["page"]))
    for label, found, expected in [
        ("statements", heads, expected_heads), ("formulas", tags, expected_tags)
    ]:
        if found != expected:
            raise ValueError(f"PDF / inventory mismatch in {label}: "
                             f"{found.items() ^ expected.items()}")
    if graph is not None:
        data = {"sha256": DIGEST, "rows": rows, "references": edges, "supplement": extra}
        graph.write_text(json.dumps(data, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    print(f"Matched {len(heads)} numbered statements and {len(tags)} formula tags. "
          f"Resolved {len(edges)} explicit inventory references.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("pdf", type=Path)
    parser.add_argument("--graph", type=Path)
    args = parser.parse_args()
    verify(args.pdf, args.graph)
