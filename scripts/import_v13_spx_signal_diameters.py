#!/usr/bin/env python3
"""Regenerate the certified autocall leg diameters in the original V13 archive."""

import argparse
from fractions import Fraction
from pathlib import Path
from zipfile import ZipFile

from import_v13_spx_duals import cuts, grid, row_order
from import_v13_spx_witnesses import (
    EXPERIMENTS_SHA, MARKETS_SHA, SETTINGS, SHARDS, arch_read, grids, parse_laws, path_def, rat, vec,
)

LEGS = {"rappel": 0, "coupon": 1, "perte": 2}


def row_labels(nx, ny, num_signals):
    common = row_order(nx, ny, ("false", "true"))
    aggregate = [r for r in common if r.startswith('.inl')]
    path = [r for r in common if r.startswith('.inr')]
    signals = [f'.inr (.inr {i})' for i in range(num_signals)]
    return [s.replace('((),', f'({b},', 1) for b in ('false', 'true') for s in aggregate] + signals + path


def model(record, label, paths, initial):
    return '\n\n'.join([
        path_def(f'{label}Tree', paths, initial).rstrip(),
        f'''{SETTINGS}theorem {label}_accepted : {label}Tree.verifyNormalizedMarket quotedMarket = true := by
  decide +kernel

noncomputable def {label} : Model first last := modelOfTree {label}Tree {label}_accepted''',
    ])


def quote_record(rec, nx, ny):
    legs = [LEGS[leg] for leg in rec['signals']]
    n = len(legs)
    name = 'Legs' + (''.join(str(j) for j in legs) if legs else 'None')
    rows = row_labels(nx, ny, n)
    cols = 4 * nx + 4 * ny + 4 * nx * ny
    if rec['dimensions'] != [len(rows), cols]:
        raise ValueError(f'wrong matrix shape {rec["dimensions"]}, expected {[len(rows), cols]}')
    indices = [i for i, _ in rec['dual']]
    if len(set(indices)) != len(indices) or any(not 0 <= i < len(rows) for i in indices):
        raise ValueError('invalid dual row indices')
    nonzero = '\n'.join(f'  | {rows[i]} => {rat(value)}' for i, value in rec['dual'])
    low, high = map(rat, (rec['lower'], rec['upper']))
    hi_paths, lo_paths = parse_laws(rec)
    initial, _ = grids(hi_paths, lo_paths)
    start = f'''namespace {name}

def leg : Fin {n} → Fin 3 := {vec(map(str, legs)) if legs else 'Fin.elim0'}

def width : ℚ := {rat(rec['width'])}
def lower : ℚ := {low}
def upper : ℚ := {high}

def data := signalProgram first last firstGrid.cell lastGrid.cell leg width

private abbrev Row := TransportRows Bool Bool (Fin {nx}) (Fin {ny}) Quote (Fin {n})

private def multiplier : Row → ℚ
{nonzero}
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multiplier
  rowCap r := ((data.linearProblem.rows r).support (multiplier r)).getD 0
  residualBound := {rat(Fraction(rec['defect']) / 12)}

{SETTINGS}theorem upper_accepted : data.verifyTransportUpper certificate upper = true := by
  decide +kernel

{SETTINGS}theorem signal_pieces : ∀ s h, (signed (signalContract first last (leg s)) h).verifyPieces
    firstGrid.cell lastGrid.cell = true := by
  decide +kernel'''
    end = f'''{SETTINGS}theorem price_gap : high.price - low.price = (lower : ℝ) := by
  change (modelOfTree highTree high_accepted).price - (modelOfTree lowTree low_accepted).price = _
  simp only [modelOfTree_price, ← Rat.cast_sub]
  exact_mod_cast (show highTree.price (thresholdContract .autocall first last).valueRat -
    lowTree.price (thresholdContract .autocall first last).valueRat = lower by decide +kernel)

{SETTINGS}theorem signal_gaps (s : Fin {n}) : |high.signal (leg s) - low.signal (leg s)| ≤ (width : ℝ) := by
  change |(modelOfTree highTree high_accepted).signal (leg s) - (modelOfTree lowTree low_accepted).signal (leg s)| ≤ _
  simp only [modelOfTree_signal, ← Rat.cast_sub, ← Rat.cast_abs]
  apply Rat.cast_le.mpr
  have h : ∀ s : Fin {n}, |highTree.price (signalContract first last (leg s)).valueRat -
      lowTree.price (signalContract first last (leg s)).valueRat| ≤ width := by decide +kernel
  exact h s

theorem price_bound (p q : Model first last) (h : ∀ s, |p.signal (leg s) - q.signal (leg s)| ≤ (width : ℝ)) :
    p.price - q.price ≤ (upper : ℝ) :=
  signalProgram_bounds first last firstGrid lastGrid leg width first_put_pieces last_put_pieces
    payout_pieces signal_pieces upper_accepted p q h

theorem bracket : legDiameter first last (Set.range leg) width ∈ Set.Icc (lower : ℝ) (upper : ℝ) :=
  diameter_bracket leg width lower upper high low price_gap signal_gaps price_bound

end {name}'''
    return '\n\n'.join([start, model(rec, 'high', hi_paths, initial), model(rec, 'low', lo_paths, initial), end])


def generate_snapshot(row, entries, shard, example, trial):
    indices = example['case']['rows']
    i, j = (r - row for r in indices)
    first, last = (entries[r] for r in indices)
    xs, ys = cuts(first, last, 'autocall')
    header = f'''import Examples.ArchivedSPXPrimal.{shard}
import Examples.ArchivedSPXSignalDiameters.Common

/-! Physical price diameter certificates for the autocall leg requests at {shard}. -/

namespace DufetelleMath.Examples.ArchivedSPXPrimal.Information.{shard}

open MathematicalFinance Optimization DufetelleMath.MeasureTheory _root_.MeasureTheory
open DufetelleMath.Examples.ArchivedSPXPrimal.{shard}

local instance (n : ℕ) : MeasurableSpace (Fin n) := ⊤
local instance (n : ℕ) : MeasurableSingletonClass (Fin n) := ⟨fun _ => trivial⟩

abbrev first := fixing{i}
abbrev last := fixing{j}

abbrev quotedMarket := market first last'''
    checks = f'''{SETTINGS}theorem first_put_pieces : ∀ (i : Fin 11) j,
    (firstGrid.cell j).verifyThreshold ((first.puts i).strike / first.forward) = true := by decide +kernel

{SETTINGS}theorem last_put_pieces : ∀ (i : Fin 11) j,
    (lastGrid.cell j).verifyThreshold ((last.puts i).strike / last.forward) = true := by decide +kernel

{SETTINGS}theorem payout_pieces : ∀ h, (signed (thresholdContract .autocall first last) h).verifyPieces
    firstGrid.cell lastGrid.cell = true := by decide +kernel'''
    examples = [r for r in example['records'] if r['mode'] == 'bandes' and (not trial or r['signals'] in
        ([], ['rappel'], ['coupon'], ['rappel', 'coupon']))]
    footer = f'end DufetelleMath.Examples.ArchivedSPXPrimal.Information.{shard}'
    return '\n\n'.join([header, grid('firstGrid', xs), grid('lastGrid', ys), checks,
        *(quote_record(r, len(xs), len(ys)) for r in examples), footer]) + '\n'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('archive', type=Path)
    parser.add_argument('--out', type=Path, default=Path('Examples/ArchivedSPXSignalDiameters'))
    parser.add_argument('--counterexample-only', action='store_true')
    args = parser.parse_args()
    with ZipFile(args.archive) as source:
        market_rows = arch_read(source, 'marches_v13.json', MARKETS_SHA)['rows']
        experiments = arch_read(source, 'experiences_v13.json', EXPERIMENTS_SHA)
    by_row = {e['case']['rows'][0]: e for e in experiments if e['case']['group'] == 'information'}
    args.out.mkdir(parents=True, exist_ok=True)
    for i, shard in enumerate(SHARDS):
        if args.counterexample_only and i != 1:
            continue
        (args.out / f'{shard}.lean').write_text(generate_snapshot(i * 4, market_rows, shard, by_row[i * 4], args.counterexample_only))


if __name__ == '__main__':
    main()
