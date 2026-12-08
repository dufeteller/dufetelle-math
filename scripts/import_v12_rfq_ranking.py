#!/usr/bin/env python3
"""Regenerate the original V12 RFQ rankings and their physical certificates."""

import argparse
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations
from pathlib import Path
from zipfile import ZipFile

from import_v13_spx_duals import grid
from import_v13_spx_witnesses import SETTINGS, arch_read, rat, vec

SOURCE_SHA = "f9cc7ff2a35a0406d7c8c18b848fc1332348023057e19e76e521aca310f86f8b"
RUNS_SHA = "61a527bbcf9f271f6c262b641b0308acfd9a18bab949d8023eff501d9cbfb59b"
BOOKS = {
    "participation": (1 + 2 * (Q("4.65") - Q("4.25")) / Q("4.25"),
                      ((Q("4.25"), 2 / Q("4.25")), (Q("4.65"), -2 / Q("4.25"))), ()),
    "note": (Q(1), ((Q("4.10"), -1 / Q("4.10")),), ((Q("4.34"), Q(".10")),)),
    "couloir": (Q(0), (), ((Q("4.23"), Q(".12")), (Q("4.57"), Q("-.12")))),
    "portefeuille": (Q(".55"), ((Q("4.16"), Q("-.15")), (Q("4.74"), Q(".09"))),
                     ((Q("4.27"), Q(".08")), (Q("4.46"), Q("-.065")), (Q("4.62"), Q(".035")))),
}
PROTOCOLS = ("voisins_125", "fixe_050")


def vector(values):
    values = tuple(values)
    return vec(map(rat, values)) if values else "Fin.elim0"


def book_text(key):
    cash, puts, digitals = BOOKS[key]
    return f"""def book : RationalTerminalPayoff (Fin {len(puts)}) (Fin {len(digitals)}) Empty where
  cash := {rat(cash)}
  putStrike := {vector(k for k, _ in puts)}
  putWeight := {vector(v for _, v in puts)}
  digitalStrike := {vector(k for k, _ in digitals)}
  digitalWeight := {vector(v for _, v in digitals)}
  atomTarget := Empty.elim
  atomWeight := Empty.elim"""


def widths(quoted, raw_bands, df, protocol):
    if protocol == "fixe_050":
        return [Q(1, 2) / (1000 * df)] * 10
    if protocol != "voisins_125":
        raise ValueError(f"unknown quotation width protocol: {protocol}")
    widths = [hi - lo for lo, hi in raw_bands]
    return [max(Q(".10"), Q(5, 8) * (widths[i - 1] + widths[i + 1])) / (1000 * df)
            for i in range(1, len(quoted), 2)]


def atomic_law(name, data, size):
    nodes = [(Q(x), Q(m)) for x, m in data]
    nodes.extend([(Q(0), Q(0))] * (size - len(nodes)))
    return f"""{SETTINGS}def {name} : RationalAtomicLaw (Fin {size}) where
  node := {vector(x for x, _ in nodes)}
  mass := {vector(m for _, m in nodes)}
  valid := by
    constructor <;> decide +kernel"""


def pool_entries(base):
    pairs = [(base["max"]["laws"][0], base["min"]["laws"][0])]
    for key, record in base.items():
        if key not in ("max", "min"):
            if len(record["laws"]) != 2:
                raise ValueError("a projected witness needs two laws")
            pairs.append(tuple(record["laws"]))
    return pairs


def gaps_for(pairs, catalogue, key):
    cash, puts, digitals = BOOKS[key]

    def strike_payoff(k, x):
        return max(0, k - x)

    def target(x):
        return cash + sum(w * strike_payoff(k, x) for k, w in puts) + sum(w for k, w in digitals if k <= x)

    def signature(law):
        nodes = [(Q(x), Q(m)) for x, m in law]
        payoff = sum(m * target(x) for x, m in nodes)
        candidates = [sum(m * strike_payoff(Q(k, 1000), x) for x, m in nodes) for k in catalogue]
        return payoff, *candidates

    return [tuple(abs(a - b) for a, b in zip(signature(hi), signature(lo), strict=True)) for hi, lo in pairs]


def pool_text(entries, gaps):
    size = max(len(law) for pair in entries for law in pair)
    lines = []
    for i, (high, low) in enumerate(entries):
        lines.extend((atomic_law(f"hi{i}", high, size), atomic_law(f"lo{i}", low, size)))
    hf = vec(f"hi{i}" for i in range(len(entries)))
    lf = vec(f"lo{i}" for i in range(len(entries)))
    lines.append(f"""def pool : TerminalWitnessPool (Fin {len(entries)}) (Fin {size}) where
  high := {hf}
  low := {lf}

{SETTINGS}theorem pool_verified : pool.verify market = true := by
  decide +kernel

{SETTINGS}theorem seed_accepted : market.verifyLaw hi0 = true := by
  decide +kernel

noncomputable def seed : market.toReal.Law := market.lawOfAccepted hi0 seed_accepted""")
    stats = "\n".join(f"  | {i if i < len(gaps) - 1 else '_'} => ⟨{rat(g)}, {vector(d)}⟩" for i, (g, *d) in enumerate(gaps))
    lines.append(f"""def cache : Fin {len(entries)} → TerminalWitnessGap (Fin 10)
{stats}

{SETTINGS}theorem cache_verified : pool.verifyGaps book strikes cache = true := by
  decide +kernel""")
    return "\n\n".join(lines)


def stage_text(stage, base, catalogue, widths, gaps):
    n = stage["budget"]
    key = ",".join(map(str, stage["selected"]))
    hedge = base[key]
    positions = dict(zip(stage["selected"], map(Q, hedge["lambda"]), strict=True))
    u = vector(positions.get(k, Q(0)) for k in catalogue)
    l = vector(-positions.get(k, Q(0)) for k in catalogue)
    idents = ", ".join(str(catalogue.index(k)) for k in stage["selected"])
    if len(stage["selected"]) != n or len(hedge["hedges"]) != 2:
        raise ValueError("invalid request stage")
    if Q(stage["minimax_upper"]) != Q(hedge["upper"]):
        raise ValueError("inconsistent selected upper bound")
    steps = [f"namespace Budget{n}", f"def chosen : Finset (Fin 10) := {{{idents}}}"]
    for name, rec, query in zip(("high", "low"), hedge["hedges"], (u, l), strict=True):
        a, b, *old = rec
        if len(old) != 11:
            raise ValueError("unexpected observed strip size")
        steps.append(f"""def {name} : TerminalPutHedge (Fin 11) (Fin 10) where
  cash := {rat(a)}
  slope := {rat(b)}
  old := {vector(old)}
  query := {query}""")
    picks = []
    requirement = Q(stage['minimax_upper']) - Q(stage['regret_bound'])
    for query in combinations(range(len(catalogue)), n):
        candidates = [g * min([1, *(widths[j] / d[j] for j in query if d[j] > 0)]) for g, *d in gaps]
        if max(candidates) < requirement:
            raise ValueError("missing exact competitor witness")
        witness = candidates.index(max(candidates))
        if witness != 0:
            picks.append(f"  | {sum(2**j for j in query)} => {witness}")
    cases = "\n".join([*picks, "  | _ => 0"])
    steps.append(f"""def pick (queries : Finset (Fin 10)) : Fin {len(gaps)} :=
  match ∑ j ∈ queries, (2 : ℕ) ^ j.val with
{cases}

def certificate : TerminalDiameterHedge (Fin 11) (Fin 10) := ⟨high, low⟩

def tolerance : ℚ := {rat(stage['regret_bound'])}

theorem tolerance_valid : 0 ≤ tolerance ∧ tolerance ≤ 1 / 10000000 := by decide +kernel

{SETTINGS}theorem accepted : certificate.verify market book chosen strikes grid.cell = true := by
  decide +kernel

theorem checkedBound : certificate.bound market width = {rat(stage['minimax_upper'])} := by
  decide +kernel

{SETTINGS}theorem competitors_verified :
    TerminalWitnessPool.verifyRegret cache pick chosen.card width (certificate.bound market width) tolerance = true := by
  decide +kernel

theorem certified_regret :
    market.requestDiameter book chosen strikes width -
      sInf ((fun q => market.requestDiameter book q strikes width) '' {{q : Finset (Fin 10) | q.card = {n}}}) ≤ (tolerance : ℝ) := by
  have h := pool.regret_sound market book chosen strikes width widths_nonnegative grid.cell grid.partition
    rfl seed certificate accepted pool_verified cache pick cache_verified competitors_verified
  simpa only [show chosen.card = {n} by decide +kernel] using h

end Budget{n}""")
    return "\n\n".join(steps)


def run_text(run, panel):
    row = panel[run["row"]]
    df = Q(row["discount"])
    forward = Q(row["forward"]) / 1000
    strikes = row["strikes"]
    raw_bands = [tuple(map(Q, quoted)) for quoted in row["bands"]]
    if df <= 0 or forward <= 0 or len(strikes) != 21 or len(raw_bands) != 21:
        raise ValueError("invalid market normalization")
    old = [Q(k, 1000) for k in strikes[::2]]
    catalogue = strikes[1::2]
    bands = vec(f"⟨some {rat(lo / (1000 * df))}, some {rat(hi / (1000 * df))}⟩" for lo, hi in raw_bands[::2])
    ws = widths(strikes, raw_bands, df, run["protocol"])
    _, bp, bd = BOOKS[run["book"]]
    cuts = sorted({Q(0), *(Q(k, 1000) for k in strikes), *(k for k, _ in bp), *(k for k, _ in bd)})
    name = f"Run{run['book'].capitalize()}{'Neighbors' if run['protocol'] == 'voisins_125' else 'Fixed'}"
    header = f"""namespace {name}

def market : RationalOneFixingMarket (Fin 11) where
  forward := {rat(forward)}
  strikes := {vector(old)}
  quotes := {bands}

def strikes : Fin 10 → ℚ := {vector(Q(k, 1000) for k in catalogue)}

def width : Fin 10 → ℚ := {vector(ws)}

theorem widths_nonnegative : ∀ j, 0 ≤ width j := by decide +kernel"""
    entries = pool_entries(run["problems"])
    gaps = gaps_for(entries, catalogue, run["book"])
    return "\n\n".join([header, book_text(run["book"]), grid("grid", cuts), pool_text(entries, gaps),
                        *(stage_text(stage, run["problems"], catalogue, ws, gaps) for stage in run["stages"]),
                        f"end {name}"])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path)
    parser.add_argument("--out", type=Path, default=Path("Examples/ArchivedRFQRanking"))
    parser.add_argument("--first-run-only", action="store_true")
    args = parser.parse_args()
    with ZipFile(args.archive) as source:
        panel = arch_read(source, "cotations_rfq.json", SOURCE_SHA)["rows"]
        runs = arch_read(source, "resultats_rfq.json", RUNS_SHA)["runs"]
    if len(panel) != 12 or Counter((r["row"], r["book"], r["protocol"]) for r in runs) != {
        (i, book, protocol): 1 for i in range(12) for book in BOOKS for protocol in PROTOCOLS
    }:
        raise ValueError("unexpected archived RFQ catalogue")
    args.out.mkdir(parents=True, exist_ok=True)
    for i in range(1 if args.first_run_only else 12):
        header = f"""import DufetelleMath.MathematicalFinance.OneFixingRFQRanking
import Foundations.MeasureTheory.RationalCutGrid
import Mathlib.Data.Fin.VecNotation

/-! Generated from the exact V12 quotation selection archive, source row {i}. -/

namespace DufetelleMath.Examples.ArchivedRFQRanking.Row{i:02d}

open MathematicalFinance Probability DufetelleMath.MeasureTheory
open scoped BigOperators"""
        blocks = [run_text(run, panel) for run in runs if run["row"] == i]
        if args.first_run_only:
            blocks = blocks[:1]
        footer = f"end DufetelleMath.Examples.ArchivedRFQRanking.Row{i:02d}"
        (args.out / f"Row{i:02d}.lean").write_text("\n\n".join([header, *blocks, footer]) + "\n")


if __name__ == "__main__":
    main()
