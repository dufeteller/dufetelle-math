#!/usr/bin/env python3
"""Regenerate the two-fixing semi-static portfolios from the original V13 data."""

import argparse
from collections import Counter
from fractions import Fraction
from pathlib import Path
from zipfile import ZipFile

from import_v13_spx_duals import grid
from import_v13_spx_witnesses import (
    BOOKS,
    EXPERIMENTS_SHA,
    MARKETS_SHA,
    SETTINGS,
    SHARDS,
    arch_read,
    rat,
    vec,
)

HEDGES_SHA = "961f5e5c7d72d1f727825c1a47d64823b3a0cb18949753b4f0aa185b366f633d"
EXPECTED_COUNTS = {"historique": 72, "strikes": 12, "stress": 18}


def fixings(row, step, shock):
    forward = Fraction(row["forward"]) * Fraction(shock.get("forward", 1))
    discount = Fraction(row["discount"]) * Fraction(shock.get("discount", 1))
    spread = Fraction(shock.get("spread", 1))
    if forward <= 0 or discount <= 0 or spread < 0 or step <= 0:
        raise ValueError("invalid normalization in portfolio source")
    strikes, bands = [], []
    for i, (strike, band) in enumerate(zip(row["strikes"], row["bands"], strict=True)):
        if i % step != 0:
            continue
        bid, ask = map(Fraction, band)
        mid = (bid + ask) / 2
        half = spread * (ask - bid) / 2
        normalized = ((mid - half) / (forward * discount), (mid + half) / (forward * discount))
        if normalized[0] > normalized[1]:
            raise ValueError("inverted normalized bid–ask interval")
        strikes.append(Fraction(strike) / forward)
        bands.append(normalized)
    return forward, discount, strikes, bands


def strip(name, strikes, bands):
    quotes = vec(f"⟨some {rat(lo)}, some {rat(hi)}⟩" for lo, hi in bands)
    return f"""def {name} : FixingPutStrip (Fin {len(strikes)}) where
  strike := {vec(map(rat, strikes))}
  quote := {quotes}"""


def fixing(name, base, forward, discount):
    return f"private def {name} : Fixing := {{ {base} with forward := {rat(forward)}, discount := {rat(discount)} }}"


def certificate(raw, sign, lower, nx, ny, nu, nv):
    dims = len(raw["delta"]), len(raw["first"]), len(raw["last"])
    if dims != (nx, nu, nv):
        raise ValueError("portfolio dimensions do not match the normalized grids")
    stem = "Upper" if sign == 1 else "Lower"
    payout = "contract" if sign == 1 else "contract.scale (-1)"
    return f"""namespace {stem}

def payout : ThresholdPayoff := {payout}

def hedge : TwoFixingHedge (Fin {nx}) (Fin {nu}) (Fin {nv}) where
  cash := {rat(raw['cash'])}
  forward := {rat(raw['forward'])}
  first := {vec(map(rat, raw['first']))}
  last := {vec(map(rat, raw['last']))}
  delta := {vec(map(rat, raw['delta']))}

def cost : ℚ := {rat(raw['cost'])}

{SETTINGS}theorem accepted : hedge.verify firstStrip lastStrip payout firstGrid.cell lastGrid.cell cost = true := by
  decide +kernel

def certified : TwoFixingHedge.Instance {nx - 1} {ny - 1} (Fin {nu}) (Fin {nv}) :=
  ⟨firstGrid, lastGrid, firstStrip, lastStrip, payout, hedge, cost, accepted⟩

{lower}

end {stem}"""


def case_module(entry, rows, experiment, shard, i, j, label):
    case = entry["case"]
    first, last = (rows[k] for k in case["rows"])
    first_shock, last_shock = case.get("shocks", ({}, {}))
    f1, d1, k1, q1 = fixings(first, case["step"], first_shock)
    f2, d2, k2, q2 = fixings(last, case["step"], last_shock)
    book = BOOKS[case["book"]]
    xs = {Fraction(0), Fraction(4400) / f1, *k1}
    ys = {Fraction(0), Fraction(3960) / f2, *k2}
    if case["book"] == "memoire":
        xs.add(Fraction(4180) / f1)
        ys.add(Fraction(4180) / f2)
    names = [
        f"namespace {label}",
        fixing("firstFixing", f"{shard}.fixing{i}", f1, d1),
        fixing("lastFixing", f"{shard}.fixing{j}", f2, d2),
        f"def contract : ThresholdPayoff := thresholdContract .{book} firstFixing lastFixing",
        strip("firstStrip", k1, q1),
        strip("lastStrip", k2, q2),
        grid("firstGrid", sorted(xs)),
        grid("lastGrid", sorted(ys)),
    ]
    for entry_sign, sign, record in zip(entry["pair"], (1, -1), experiment["records"][:2], strict=True):
        if record["mode"] != ("haut" if sign == 1 else "bas"):
            raise ValueError("unexpected source portfolio sign")
        source_lower = rat(record["lower"])
        if case["group"] == "historique":
            primal = f"{shard}.Fixings{i}{j}{book.capitalize()}"
            law = f"{primal}.highLaw" if sign == 1 else f"{primal}.lowLaw"
            expected = f"{law}.price {primal}.contract"
            if sign == -1:
                expected = f"-({expected})"
            theorem = f"{primal}.high_price" if sign == 1 else f"{primal}.low_price"
            gap = f"""theorem witness_gap :
    0 ≤ cost - ({expected}) ∧ cost - ({expected}) ≤ (1 / 100000 : ℚ) := by
  rw [{theorem}]
  decide +kernel"""
        else:
            gap = f"""theorem reported_gap :
    0 ≤ cost - {source_lower} ∧ cost - {source_lower} ≤ (1 / 100000 : ℚ) := by
  decide +kernel"""
        names.append(certificate(entry_sign["hedge"], sign, gap, len(xs), len(ys), len(k1), len(k2)))
    names.append(f"end {label}")
    return "\n\n".join(names)


def load(archive):
    with ZipFile(archive) as source:
        rows = arch_read(source, "marches_v13.json", MARKETS_SHA)["rows"]
        portfolios = arch_read(source, "couvertures_v13.json", HEDGES_SHA)
        experiments = arch_read(source, "experiences_v13.json", EXPERIMENTS_SHA)
    selected = [e for e in experiments if e["case"]["group"] in EXPECTED_COUNTS]
    if Counter(p["case"]["group"] for p in portfolios) != EXPECTED_COUNTS:
        raise ValueError("unexpected coverage counts")
    if [p["case"] for p in portfolios] != [p["case"] for p in selected]:
        raise ValueError("portfolio and experiment case schedules disagree")
    return rows, portfolios, selected


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path)
    parser.add_argument("--out", type=Path, default=Path("Examples/ArchivedSPXHedges"))
    args = parser.parse_args()
    rows, portfolios, experiments = load(args.archive)
    args.out.mkdir(parents=True, exist_ok=True)
    for s, shard in enumerate(SHARDS):
        blocks = []
        for order, (entry, experiment) in enumerate(zip(portfolios, experiments, strict=True)):
            a, b = entry["case"]["rows"]
            if a // 4 != s:
                continue
            if b // 4 != s:
                raise ValueError("fixings must belong to the same snapshot")
            label = f"Case{order:03d}"
            blocks.append(case_module(entry, rows, experiment, shard, a % 4, b % 4, label))
        header = f"""import Examples.ArchivedSPXDual.Common
import Examples.ArchivedSPXPrimal.{shard}
import DufetelleMath.MathematicalFinance.TwoFixingHedgeCertificate
import Mathlib.Data.Fin.VecNotation

/-! Generated from the exact V13 portfolio data at the {shard} snapshot. -/

namespace DufetelleMath.Examples.ArchivedSPXPrimal.SemiStatic.{shard}

open MathematicalFinance DufetelleMath.MeasureTheory DufetelleMath.Optimization
open scoped BigOperators"""
        footer = f"end DufetelleMath.Examples.ArchivedSPXPrimal.SemiStatic.{shard}"
        (args.out / f"{shard}.lean").write_text("\n\n".join([header, *blocks, footer]) + "\n")


if __name__ == "__main__":
    main()
