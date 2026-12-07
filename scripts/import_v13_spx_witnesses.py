#!/usr/bin/env python3
"""Regenerate the historical SPX primal witnesses from Sources_et_calculs_V13.zip."""

import argparse
from fractions import Fraction
from hashlib import sha256
from itertools import combinations
import json
from pathlib import Path
from zipfile import ZipFile

EXPERIMENTS_SHA = "970ab4fb6534658318a8f5ac499d3c564dec6dd591e92ea4272d0a84f65bdd13"
MARKETS_SHA = "f531a2dd68b452f1e191d39dff247c820318441d963155e4f1f0f08ecc9d0760"
SHARDS = ("February0939", "August1545", "AugustClose", "September1030",
          "September1330", "September1530")
BOOKS = {"autocall": "autocall", "memoire": "memory"}
SETTINGS = "set_option maxRecDepth 8192 in\nset_option maxHeartbeats 0 in\n"


def arch_read(archive, name, digest):
    data = archive.read(name)
    if sha256(data).hexdigest() != digest:
        raise ValueError(f"{name} does not match the V13 archive")
    return json.loads(data)


def rat(value):
    q = Fraction(value)
    if q.denominator == 1:
        return str(q.numerator) if q >= 0 else f"({q.numerator})"
    return f"({q.numerator} / {q.denominator})"


def vec(items):
    return "![\n    " + ",\n    ".join(items) + "]"


def grids(*paths):
    initial = sorted({x for law in paths for x, _, _ in law})
    terminal = sorted({y for law in paths for _, y, _ in law})
    return initial, terminal


def path_def(name, paths, initial):
    indices = {value: index for index, value in enumerate(initial)}
    return (
        f"def {name} : RationalPathTree (Fin {len(initial)}) (Fin {len(paths)}) where\n"
        f"  initial := {vec(map(rat, initial))}\n"
        f"  node := ![{', '.join(str(indices[x]) for x, _, _ in paths)}]\n"
        f"  terminal := {vec(rat(y) for _, y, _ in paths)}\n"
        f"  mass := {vec(rat(m) for _, _, m in paths)}\n"
    )


def fixing(row, i):
    pairs = zip(row["strikes"][::2], row["bands"][::2], strict=True)
    puts = vec(f"⟨{strike}, {rat(bid)}, {rat(ask)}⟩" for strike, (bid, ask) in pairs)
    return (
        f"/-- Expiry {row['expiry']}, with every second strike from the source snapshot. -/\n"
        f"def fixing{i} : Fixing where\n"
        f"  forward := {rat(row['forward'])}\n"
        f"  discount := {rat(row['discount'])}\n"
        f"  puts := {puts}\n"
    )


def parse_laws(record):
    return [[tuple(map(Fraction, path)) for path in law] for law in record["laws"]]


def case_module(entry, i, j, book):
    case = entry["case"]
    if case != {"group": "historique", "rows": case["rows"], "book": book, "step": 2}:
        raise ValueError(f"unexpected historical contract: {case}")
    high, low, pair = entry["records"]
    if ([r["mode"] for r in (high, low, pair)] != ["haut", "bas", "courbes"]
            or any(r["signals"] for r in (high, low, pair))):
        raise ValueError(f"unexpected historical records: {case}")
    high_law, = parse_laws(high)
    low_law, = parse_laws(low)
    left, right = parse_laws(pair)
    initial, terminal = grids(left, right)
    book_name = BOOKS[book]
    namespace = f"Fixings{i}{j}{book_name.capitalize()}"
    lines = [
        f"namespace {namespace}",
        f"def quotedMarket := market fixing{i} fixing{j}",
        f"def contract := payoff .{book_name} fixing{i} fixing{j}",
    ]
    for name, law, coordinates in (
        ("highLaw", high_law, grids(high_law)[0]),
        ("lowLaw", low_law, grids(low_law)[0]),
        ("pairLeft", left, initial),
        ("pairRight", right, initial),
    ):
        lines += [
            path_def(name, law, coordinates).rstrip(),
            SETTINGS + f"theorem {name}_accepted : {name}.verifyNormalizedMarket quotedMarket = true :=\n"
            "  by decide +kernel",
        ]
    lines += [
        SETTINGS + "theorem high_price : "
        f"highLaw.price contract = {rat(high['lower'])} := by decide +kernel",
        SETTINGS + "theorem low_price : "
        f"lowLaw.price contract = {rat(-Fraction(low['lower']))} := by decide +kernel",
    ]
    terminal_index = {y: index for index, y in enumerate(terminal)}
    for side, law in (("left", left), ("right", right)):
        labels = ", ".join(str(terminal_index[y]) for _, y, _ in law)
        lines.append(f"def {side}Labels : Fin {len(law)} → Fin {len(terminal)} := ![{labels}]")
    lines += [
        f"def terminalGrid : Fin {len(terminal)} → ℚ := {vec(map(rat, terminal))}",
        SETTINGS + "theorem common_marginals :\n"
        "    pairLeft.verifyCommonMarginals pairRight terminalGrid leftLabels rightLabels = true :=\n"
        "  by decide +kernel",
        SETTINGS + "theorem price_gap : pairLeft.price contract - pairRight.price contract =\n"
        f"    {rat(pair['lower'])} := by decide +kernel",
        f"end {namespace}",
    ]
    return "\n\n".join(lines)


def generate(archive, output, first_pair_only=False):
    with ZipFile(archive) as source:
        entries = arch_read(source, "experiences_v13.json", EXPERIMENTS_SHA)
        rows = arch_read(source, "marches_v13.json", MARKETS_SHA)["rows"]
    historical = [entry for entry in entries if entry["case"]["group"] == "historique"]
    cases = {(tuple(z["case"]["rows"]), z["case"]["book"]): z for z in historical}
    expected = {(ij, book) for base in range(0, 24, 4)
                for ij in combinations(range(base, base + 4), 2) for book in BOOKS}
    if len(historical) != len(expected) or cases.keys() != expected or len(rows) != 24:
        raise ValueError("the archive does not contain the complete historical panel")

    output.mkdir(parents=True, exist_ok=True)
    for shard_index, shard in enumerate(SHARDS):
        if first_pair_only and shard_index != 0:
            break
        base = 4 * shard_index
        first = rows[base]
        snapshot = first["date"], first["time"]
        if any((row["date"], row["time"]) != snapshot for row in rows[base:base + 4]):
            raise ValueError(f"the rows for {snapshot} span more than one snapshot")
        root = f"DufetelleMath.Examples.ArchivedSPXPrimal.{shard}"
        sections = [
            "import Examples.ArchivedSPXPrimal.Common\n\n"
            f"/-! SPX {first['date']} at {first['time']} New York. "
            "Regenerate with `scripts/import_v13_spx_witnesses.py`. -/",
            f"namespace {root}",
            "open DufetelleMath.MathematicalFinance",
        ]
        for i, row in enumerate(rows[base:base + 4]):
            sections.append(fixing(row, i).rstrip())
        pairs = [(0, 1)] if first_pair_only else list(combinations(range(4), 2))
        for i, j in pairs:
            for book in BOOKS:
                sections.append(case_module(cases[(base + i, base + j), book], i, j, book))
        sections.append(f"end {root}")
        (output / f"{shard}.lean").write_text("\n\n".join(sections) + "\n", encoding="utf-8")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path)
    parser.add_argument("--output", type=Path,
                        default=Path(__file__).resolve().parents[1] / "Examples" /
                        "ArchivedSPXPrimal")
    parser.add_argument("--first-pair-only", action="store_true",
                        help="generate one pair of expiries for quick verification")
    args = parser.parse_args()
    generate(args.archive, args.output, args.first_pair_only)


if __name__ == "__main__":
    main()
