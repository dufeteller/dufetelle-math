#!/usr/bin/env python3
"""Regenerate the historical SPX upper certificates from the original V13 archive."""

import argparse
from fractions import Fraction
from itertools import combinations
from pathlib import Path
from zipfile import ZipFile

from import_v13_spx_witnesses import (
    BOOKS, EXPERIMENTS_SHA, MARKETS_SHA, SETTINGS, SHARDS, arch_read, rat, vec,
)

MODES = {"haut": "high", "bas": "low", "courbes": "dependence"}
OBJECTIVES = {
    "haut": ("Unit", "fun _ => contract", "primal.highLaw.price primal.contract", "high_price"),
    "bas": ("Unit", "fun _ => contract.scale (-1)", "-primal.lowLaw.price primal.contract", "low_price"),
    "courbes": (
        "Bool", "fun h => if h then contract.scale (-1) else contract",
        "primal.pairLeft.price primal.contract - primal.pairRight.price primal.contract", "price_gap",
    ),
}


def cuts(first, last, book):
    first_forward = Fraction(first["forward"])
    last_forward = Fraction(last["forward"])
    initial = {Fraction(0), Fraction(4400) / first_forward}
    terminal = {Fraction(0), Fraction(3960) / last_forward}
    initial.update(Fraction(k) / first_forward for k in first["strikes"][::2])
    terminal.update(Fraction(k) / last_forward for k in last["strikes"][::2])
    if book == "memoire":
        initial.add(Fraction(4180) / first_forward)
        terminal.add(Fraction(4180) / last_forward)
    return sorted(initial), sorted(terminal)


def row_order(nx, ny, model_labels):
    # The source builds one aggregate for all these cases, then one set of
    # balance rows per model. The terminal node order is left, then right.
    rows = [".inl ((), .inl false)", ".inl ((), .inl true)"]
    for i in range(nx):
        rows.append(f".inl ((), .inr (.inl (⟨{i}, _⟩, false)))")
        if i + 1 < nx:
            rows.append(f".inl ((), .inr (.inl (⟨{i}, _⟩, true)))")
    for leg in ("inl", "inr"):
        rows.extend(f".inl ((), .inr (.inr (.{leg} ⟨{i}, _⟩)))" for i in range(11))
    for model in model_labels:
        for j in range(ny):
            rows.extend(f".inr (.inl ({model}, .inl ({j}, {side})))" for side in ("false", "true"))
        for i in range(nx):
            rows.extend(f".inr (.inl ({model}, .inr ({i}, {moment})))" for moment in ("false", "true"))
    return rows


def grid(name, values):
    return (
        f"def {name} : RationalCutGrid {len(values) - 1} where\n"
        f"  cut := {vec(map(rat, values))}\n"
        "  zero := by decide +kernel\n"
        "  increasing := by unfold StrictMono; decide +kernel"
    )


def physical_bound(mode, i, j):
    law = f"FixingLaw fixing{i} fixing{j} Ω"
    stem = f"outerMarket_bounds_laws fixing{i} fixing{j} firstGrid lastGrid"
    if mode == "courbes":
        return f"""theorem price_bound {{Ω : Type*}} [MeasurableSpace Ω] (left right : {law})
    (hcommon : left.SameMarginals right) :
    left.price contract - right.price contract ≤ (bound : ℝ) := by
  let laws := fun h : Bool => if h then right else left
  have h (h : Bool) : (laws h).SameMarginals (laws false) := by
    cases h
    · exact FixingLaw.SameMarginals.refl left
    · exact hcommon.symm
  have hbound := {stem}
    (fun (_ : Bool) => ()) payout (fun _ => false) laws h
    first_put_pieces last_put_pieces payoff_pieces accepted
  simpa [laws, payout, Fintype.sum_bool, sub_eq_add_neg, add_comm] using hbound"""
    signed = "law.price contract" if mode == "haut" else "-law.price contract"
    return f"""theorem price_bound {{Ω : Type*}} [MeasurableSpace Ω] (law : {law}) :
    {signed} ≤ (bound : ℝ) := by
  have hbound := {stem}
    (fun (_ : Unit) => ()) payout (fun _ => ()) (fun _ => law) (fun _ => FixingLaw.SameMarginals.refl law)
    first_put_pieces last_put_pieces payoff_pieces accepted
  simpa [payout] using hbound"""


def certificate(record, i, j, nx, ny, primal):
    mode = record["mode"]
    model_type, objective, observed, observed_theorem = OBJECTIVES[mode]
    observed = observed.replace("primal.", primal + ".")
    models = ("false", "true") if mode == "courbes" else ("()",)
    rows = row_order(nx, ny, models)
    cols = 2 * nx + 2 * ny + len(models) * nx * 2 * ny
    if record["dimensions"] != [len(rows), cols] or record["signals"]:
        raise ValueError(f"{mode}: unexpected transport matrix dimensions or signals")
    if len({index for index, _ in record["dual"]}) != len(record["dual"]):
        raise ValueError(f"{mode}: repeated row in certificate")
    nonzero = "\n".join(f"  | {rows[row]} => {rat(value)}" for row, value in record["dual"])
    width = Fraction(record["defect"]) / (4 + 2 * len(models))
    bound = rat(record["upper"])
    namespace = MODES[mode].capitalize()
    return f"""namespace {namespace}

def payout : {model_type} → ThresholdPayoff := {objective}

def data := outerMarket fixing{i} fixing{j} firstGrid.cell lastGrid.cell (fun (_ : {model_type}) => ()) payout

private abbrev Row := TransportRows Unit {model_type} (Fin {nx}) (Fin {ny}) Quote Empty

private def multipliers : Row → ℚ
{nonzero}
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multipliers
  rowCap i := ((data.linearProblem.rows i).support (multipliers i)).getD 0
  residualBound := {rat(width)}

def bound : ℚ := {bound}

{SETTINGS}theorem accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel

{SETTINGS}theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem witness_gap :
    0 ≤ bound - ({observed}) ∧ bound - ({observed}) ≤ (1 / 100000 : ℚ) := by
  rw [{primal}.{observed_theorem}]
  decide +kernel

{physical_bound(mode, i, j)}

end {namespace}"""


def market_case(first, last, case, i, j, book, shard):
    if case["case"].get("step") != 2 or [r["mode"] for r in case["records"]] != list(MODES):
        raise ValueError("unexpected historical case")
    initial, terminal = cuts(first, last, book)
    lean_book = BOOKS[book]
    namespace = f"Fixings{i}{j}{lean_book.capitalize()}"
    qualified = f"DufetelleMath.Examples.ArchivedSPXPrimal.{shard}.{namespace}"
    sections = [
        f"namespace {namespace}",
        grid("firstGrid", initial), grid("lastGrid", terminal),
        f"def contract := thresholdContract .{lean_book} fixing{i} fixing{j}",
        SETTINGS + "theorem first_put_pieces : ∀ (i : Fin 11) j,\n"
        f"    (firstGrid.cell j).verifyThreshold ((fixing{i}.puts i).strike / fixing{i}.forward) = true :=\n"
        "  by decide +kernel",
        SETTINGS + "theorem last_put_pieces : ∀ (i : Fin 11) j,\n"
        f"    (lastGrid.cell j).verifyThreshold ((fixing{j}.puts i).strike / fixing{j}.forward) = true :=\n"
        "  by decide +kernel",
    ]
    sections.extend(certificate(r, i, j, len(initial), len(terminal), qualified) for r in case["records"])
    sections.append(f"end {namespace}")
    return "\n\n".join(sections)


def generate(archive, output, first_pair_only=False):
    with ZipFile(archive) as source:
        entries = arch_read(source, "experiences_v13.json", EXPERIMENTS_SHA)
        rows = arch_read(source, "marches_v13.json", MARKETS_SHA)["rows"]
    historical = [z for z in entries if z["case"]["group"] == "historique"]
    cases = {(tuple(z["case"]["rows"]), z["case"]["book"]): z for z in historical}
    expected = {(ij, book) for base in range(0, 24, 4)
                for ij in combinations(range(base, base + 4), 2) for book in BOOKS}
    if len(historical) != len(expected) or cases.keys() != expected or len(rows) != 24:
        raise ValueError("the archive does not contain the complete historical panel")

    output.mkdir(parents=True, exist_ok=True)
    for index, shard in enumerate(SHARDS):
        if first_pair_only and index != 0:
            break
        base = 4 * index
        name = f"DufetelleMath.Examples.ArchivedSPXDual.{shard}"
        sections = [
            "import Examples.ArchivedSPXDual.Common\n"
            f"import Examples.ArchivedSPXPrimal.{shard}\n\n"
            "/-! SPX continuous upper certificates. Regenerate with `scripts/import_v13_spx_duals.py`. -/",
            f"namespace {name}",
            "open DufetelleMath.MeasureTheory DufetelleMath.MathematicalFinance DufetelleMath.Optimization",
            "open DufetelleMath.Examples.ArchivedSPXPrimal",
            f"open DufetelleMath.Examples.ArchivedSPXPrimal.{shard}",
        ]
        pairs = [(0, 1)] if first_pair_only else list(combinations(range(4), 2))
        for i, j in pairs:
            for book in BOOKS:
                z = cases[(base + i, base + j), book]
                sections.append(market_case(rows[base + i], rows[base + j], z, i, j, book, shard))
        sections.append(f"end {name}")
        (output / f"{shard}.lean").write_text("\n\n".join(sections) + "\n", encoding="utf-8")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path)
    parser.add_argument("--output", type=Path,
                        default=Path(__file__).resolve().parents[1] / "Examples" / "ArchivedSPXDual")
    parser.add_argument("--first-pair-only", action="store_true",
                        help="generate one pair of expiries for quick verification")
    args = parser.parse_args()
    generate(args.archive, args.output, args.first_pair_only)


if __name__ == "__main__":
    main()
