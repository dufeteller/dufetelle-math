#!/usr/bin/env python3
"""Regenerate certified coupon envelopes and their witnesses from the V13 archive."""

import argparse
from fractions import Fraction
from pathlib import Path
from zipfile import ZipFile

from import_v13_spx_duals import cuts, grid, row_order
from import_v13_spx_witnesses import MARKETS_SHA, SETTINGS, SHARDS, arch_read, grids, parse_laws, path_def, rat, vec

RIBBONS_SHA = "80fdabbb2f3ccdc36cb3af746d52257a1306de7c6e1eb762d0c0640f099e0ca8"


def terminal_labels(name, paths, terminal):
    indices = {value: i for i, value in enumerate(terminal)}
    return f"def {name} : Fin {len(paths)} → Fin {len(terminal)} := " + vec(str(indices[y]) for _, y, _ in paths)


def node(index, record, nx, ny):
    if len(record["laws"]) != 2:
        raise ValueError("a coupon node needs both common-marginal witnesses")
    high, low = parse_laws(record)
    width = max(len(high), len(low))
    # The common finite probability space only needs zero-weight labels to pad the shorter tree.
    for paths in (high, low):
        paths.extend([(paths[0][0], paths[0][1], Fraction(0))] * (width - len(paths)))
    initial, terminal = grids(high, low)
    source_rows = row_order(nx, ny, ("false", "true"))
    sparse = record["dual"]
    if len({index for index, _ in sparse}) != len(sparse) or any(not 0 <= i < len(source_rows) for i, _ in sparse):
        raise ValueError("invalid sparse row index")
    weights = "\n".join(f"  | {source_rows[i]} => {rat(value)}" for i, value in sparse)
    return "\n\n".join([
        f"namespace Node{index}",
        f"def rate : ℚ := {rat(record['coupon'])}\ndef lower : ℚ := {rat(record['lower'])}\n"
        f"def upper : ℚ := {rat(record['upper'])}\ndef slope : ℚ := {rat(record['slope'])}",
        "def lowerLine : AffineLine ℚ := ⟨slope, lower - rate * slope⟩",
        path_def("highTree", high, initial).rstrip(),
        path_def("lowTree", low, initial).rstrip(),
        f"def terminalGrid : Fin {len(terminal)} → ℚ := " + vec(map(rat, terminal)),
        terminal_labels("highLabel", high, terminal),
        terminal_labels("lowLabel", low, terminal),
        f"""{SETTINGS}theorem high_accepted : highTree.verifyNormalizedMarket quotedMarket = true := by
  decide +kernel

{SETTINGS}theorem low_accepted : lowTree.verifyNormalizedMarket quotedMarket = true := by
  decide +kernel

{SETTINGS}theorem same_marginals : highTree.verifyCommonMarginals lowTree terminalGrid highLabel lowLabel = true := by
  decide +kernel

noncomputable def witness : Coupon.Pair fixing0 fixing2 :=
  Coupon.Pair.ofTrees highTree lowTree high_accepted low_accepted terminalGrid highLabel lowLabel same_marginals

{SETTINGS}theorem witness_objective :
    highTree.price (Coupon.contract fixing0 fixing2 rate).valueRat -
      lowTree.price (Coupon.contract fixing0 fixing2 rate).valueRat = lower := by
  decide +kernel

{SETTINGS}theorem witness_exposure :
    highTree.price (Coupon.exposure fixing0 fixing2).valueRat -
      lowTree.price (Coupon.exposure fixing0 fixing2).valueRat = slope := by
  decide +kernel

theorem lower_line_valid : lowerLine.toReal = witness.line :=
  Coupon.Pair.ofTrees_line highTree lowTree high_accepted low_accepted terminalGrid highLabel lowLabel
    same_marginals rate lower slope witness_objective witness_exposure

def payout (h : Bool) : ThresholdPayoff :=
  if h then (Coupon.contract fixing0 fixing2 rate).scale (-1) else Coupon.contract fixing0 fixing2 rate

def data := outerMarket fixing0 fixing2 firstGrid.cell lastGrid.cell (fun (_ : Bool) => ()) payout

private abbrev Row := TransportRows Unit Bool (Fin {nx}) (Fin {ny}) Quote Empty

private def multiplier : Row → ℚ
{weights}
  | _ => 0

private def rowCap (i : Row) : ℚ := ((data.linearProblem.rows i).support (multiplier i)).getD 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multiplier
  rowCap := rowCap
  residualBound := (upper - (∑ i, rowCap i)) / 8

{SETTINGS}theorem accepted : data.verifyTransportUpper certificate upper = true := by
  decide +kernel

{SETTINGS}theorem payoff_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel

theorem upper_node (p : Coupon.Pair fixing0 fixing2) : p.line.eval (rate : ℝ) ≤ (upper : ℝ) :=
  Coupon.node_upper firstGrid lastGrid rate upper first_put_pieces last_put_pieces payoff_pieces accepted p""",
        f"end Node{index}",
    ])


def generate(entry, rows, shard, index):
    expected = {"rows": [index * 4, index * 4 + 2], "book": "autocall", "step": 2}
    if entry["case"] != expected:
        raise ValueError("unexpected coupon case")
    records = entry["records"]
    rates = [Fraction(r["coupon"]) for r in records]
    if len(rates) != 5 or rates[0] != 0 or rates[-1] != Fraction(4, 25) or rates != sorted(set(rates)):
        raise ValueError("unexpected coupon knot geometry")
    first, last = (rows[i] for i in expected["rows"])
    xs, ys = cuts(first, last, "autocall")
    nx, ny = len(xs), len(ys)
    header = f"""import Examples.ArchivedSPXPrimal.{shard}
import Examples.ArchivedSPXRibbons.Common

/-! Generated from the exact V13 coupon envelope at {shard}. -/

namespace DufetelleMath.Examples.ArchivedSPXPrimal.Coupon.{shard}

open MathematicalFinance Optimization ConvexEnvelope DufetelleMath.MeasureTheory _root_.MeasureTheory
open DufetelleMath.Examples.ArchivedSPXPrimal.{shard}
open scoped BigOperators

local instance (n : ℕ) : MeasurableSpace (Fin n) := ⊤
local instance (n : ℕ) : MeasurableSingletonClass (Fin n) := ⟨fun _ => trivial⟩

def quotedMarket := market fixing0 fixing2"""
    put_checks = f"""{SETTINGS}theorem first_put_pieces : ∀ (i : Fin 11) j,
    (firstGrid.cell j).verifyThreshold ((fixing0.puts i).strike / fixing0.forward) = true := by
  decide +kernel

{SETTINGS}theorem last_put_pieces : ∀ (i : Fin 11) j,
    (lastGrid.cell j).verifyThreshold ((fixing2.puts i).strike / fixing2.forward) = true := by
  decide +kernel"""
    nodes = [node(i, rec, nx, ny) for i, rec in enumerate(records)]
    rate_grid = grid("couponGrid", rates)
    uppers = vec(f"Node{i}.upper" for i in range(len(rates)))
    lowers = vec(f"Node{i}.lowerLine" for i in range(len(rates)))
    upper_proofs = "\n".join(f"    · exact Node{i}.upper_node p" for i in range(len(rates)))
    lower_proofs = "\n".join(f"    · exact ⟨Node{i}.witness, Node{i}.lower_line_valid⟩" for i in range(len(rates)))
    last_part = f"""def table : Table 3 where
  grid := couponGrid
  upper := {uppers}
  lower := {lowers}

{SETTINGS}theorem accepted_table : table.verifyWidth (1 / 40000) = true := by
  decide +kernel

/-- The selected market's physical common-marginal value is uniformly
marked to within 0.125 basis points on the full coupon interval. -/
theorem uniform_mark {{t : ℝ}} (ht : t ∈ Set.Icc (0 : ℝ) (4 / 25)) :
    ∃ i, let s := table.segment i
      t ∈ Set.Icc (s.left : ℝ) (s.right : ℝ) ∧
      |Coupon.value fixing0 fixing2 t - (s.upper.toReal.eval t +
        max (s.lowerLeft.toReal.eval t) (s.lowerRight.toReal.eval t)) / 2| ≤ (1 / 80000 : ℝ) := by
  let _ : Nonempty (Coupon.Pair fixing0 fixing2) := ⟨Node0.witness⟩
  have he : (table.grid.cut (Fin.last 4) : ℚ) = 4 / 25 := by decide +kernel
  have hr : ((table.grid.cut (Fin.last 4) : ℚ) : ℝ) = 4 / 25 := by rw [he]; norm_num
  have h := Coupon.ribbon_sound (first := fixing0) (last := fixing2) table (1 / 40000) accepted_table ?_ ?_ (t := t) (by rwa [hr])
  · simpa only [show ((1 / 40000 : ℚ) : ℝ) / 2 = 1 / 80000 by norm_num] using h
  · intro j p
    fin_cases j
{upper_proofs}
  · intro j
    fin_cases j
{lower_proofs}

end DufetelleMath.Examples.ArchivedSPXPrimal.Coupon.{shard}"""
    return "\n\n".join([header, grid("firstGrid", xs), grid("lastGrid", ys), put_checks, *nodes, rate_grid, last_part]) + "\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path)
    parser.add_argument("--out", type=Path, default=Path("Examples/ArchivedSPXRibbons"))
    args = parser.parse_args()
    with ZipFile(args.archive) as source:
        rows = arch_read(source, "marches_v13.json", MARKETS_SHA)["rows"]
        entries = arch_read(source, "ruban_v13.json", RIBBONS_SHA)
    args.out.mkdir(parents=True, exist_ok=True)
    for i, (entry, shard) in enumerate(zip(entries, SHARDS, strict=True)):
        (args.out / f"{shard}.lean").write_text(generate(entry, rows, shard, i))


if __name__ == "__main__":
    main()
