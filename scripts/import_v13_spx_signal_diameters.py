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
SPREADS_SHA = "a80e6cd018deeefdfac4fe8c6b3aabbfc9a67efb63322aa30df919bcfefa955f"


PUT_CHECKS = f'''{SETTINGS}theorem first_put_pieces : ∀ (i : Fin 11) j,
    (firstGrid.cell j).verifyThreshold ((first.puts i).strike / first.forward) = true := by decide +kernel

{SETTINGS}theorem last_put_pieces : ∀ (i : Fin 11) j,
    (lastGrid.cell j).verifyThreshold ((last.puts i).strike / last.forward) = true := by decide +kernel'''

SNAPSHOT_CHECKS = PUT_CHECKS + f'''

{SETTINGS}theorem payout_pieces : ∀ h, (signed (thresholdContract .autocall first last) h).verifyPieces
    firstGrid.cell lastGrid.cell = true := by decide +kernel'''


def row_labels(nx, ny, num_signals, *, common_marginals=False):
    common = row_order(nx, ny, ("false", "true"))
    aggregate = [r for r in common if r.startswith('.inl')]
    path = [r for r in common if r.startswith('.inr')]
    signals = [f'.inr (.inr {i})' for i in range(num_signals)]
    if common_marginals:
        return aggregate + signals + path
    return [s.replace('((),', f'({b},', 1) for b in ('false', 'true') for s in aggregate] + signals + path


def model(record, label, paths, initial):
    return '\n\n'.join([
        path_def(f'{label}Tree', paths, initial).rstrip(),
        f'''{SETTINGS}theorem {label}_accepted : {label}Tree.verifyNormalizedMarket quotedMarket = true := by
  decide +kernel

noncomputable def {label} : Model first last := modelOfTree {label}Tree {label}_accepted''',
    ])


def common_witness(hi_paths, lo_paths, terminal):
    labels = {value: i for i, value in enumerate(terminal)}
    high_labels = vec(str(labels[y]) for _, y, _ in hi_paths)
    low_labels = vec(str(labels[y]) for _, y, _ in lo_paths)
    return f'''def terminalGrid : Fin {len(terminal)} → ℚ := {vec(map(rat, terminal))}
def highLabels : Fin {len(hi_paths)} → Fin {len(terminal)} := {high_labels}
def lowLabels : Fin {len(lo_paths)} → Fin {len(terminal)} := {low_labels}

{SETTINGS}theorem common_accepted :
    highTree.verifyCommonMarginals lowTree terminalGrid highLabels lowLabels = true := by
  decide +kernel

theorem common_marginals : high.SameMarginals low :=
  modelOfTree_sameMarginals high_accepted low_accepted common_accepted'''


def quote_record(rec, nx, ny, *, name=None, exact_spread=False, common_marginals=False):
    legs = [LEGS[leg] for leg in rec['signals']]
    n = len(legs)
    name = name or 'Legs' + (''.join(str(j) for j in legs) if legs else 'None')
    rows = row_labels(nx, ny, n, common_marginals=common_marginals)
    blocks = 1 if common_marginals else 2
    cols = 2 * blocks * (nx + ny) + 4 * nx * ny
    if rec['dimensions'] != [len(rows), cols]:
        raise ValueError(f'wrong matrix shape {rec["dimensions"]}, expected {[len(rows), cols]}')
    indices = [i for i, _ in rec['dual']]
    if len(set(indices)) != len(indices) or any(not 0 <= i < len(rows) for i in indices):
        raise ValueError('invalid dual row indices')
    nonzero = '\n'.join(f'  | {rows[i]} => {rat(value)}' for i, value in rec['dual'])
    low, high = map(rat, (rec['lower'], rec['upper']))
    hi_paths, lo_paths = parse_laws(rec)
    initial, terminal = grids(hi_paths, lo_paths)
    block_type = 'Unit' if common_marginals else 'Bool'
    program = ('groupedSignalProgram first last firstGrid.cell lastGrid.cell (fun _ => ()) leg width'
               if common_marginals else 'signalProgram first last firstGrid.cell lastGrid.cell leg width')
    start = f'''namespace {name}

def leg : Fin {n} → Fin 3 := {vec(map(str, legs)) if legs else 'Fin.elim0'}

def width : ℚ := {rat(rec['width'])}
def lower : ℚ := {low}
def upper : ℚ := {high}

def data := {program}

private abbrev Row := TransportRows {block_type} Bool (Fin {nx}) (Fin {ny}) Quote (Fin {n})

private def multiplier : Row → ℚ
{nonzero}
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multiplier
  rowCap r := ((data.linearProblem.rows r).support (multiplier r)).getD 0
  residualBound := {rat(Fraction(rec['defect']) / (4 * blocks + 4))}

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
  exact h s'''
    parts = [start, model(rec, 'high', hi_paths, initial), model(rec, 'low', lo_paths, initial), end]
    if common_marginals:
        parts.append(common_witness(hi_paths, lo_paths, terminal))
        parts.append('''theorem price_bound (p q : Model first last) (hcommon : p.SameMarginals q)
    (h : ∀ s, |p.signal (leg s) - q.signal (leg s)| ≤ (width : ℝ)) :
    p.price - q.price ≤ (upper : ℝ) :=
  groupedSignalProgram_bounds first last firstGrid lastGrid leg width (fun _ => ()) (fun _ => false)
    first_put_pieces last_put_pieces payout_pieces signal_pieces upper_accepted p q
    (fun b => by cases b; exacts [⟨rfl, rfl⟩, hcommon.symm]) h

theorem bracket : legDiameterWith first last (Set.range leg) width Model.SameMarginals ∈
    Set.Icc (lower : ℝ) (upper : ℝ) :=
  diameter_bracket_with leg width Model.SameMarginals lower upper high low common_marginals
    price_gap signal_gaps price_bound''')
    else:
        parts[-1] += '''

theorem price_bound (p q : Model first last) (h : ∀ s, |p.signal (leg s) - q.signal (leg s)| ≤ (width : ℝ)) :
    p.price - q.price ≤ (upper : ℝ) :=
  signalProgram_bounds first last firstGrid lastGrid leg width first_put_pieces last_put_pieces
    payout_pieces signal_pieces upper_accepted p q h

theorem bracket : legDiameter first last (Set.range leg) width ∈ Set.Icc (lower : ℝ) (upper : ℝ) :=
  diameter_bracket leg width lower upper high low price_gap signal_gaps price_bound'''
    if exact_spread and Fraction(rec['lower']) == Fraction(rec['upper']) == 3 * Fraction(rec['width']):
        parts.append('''/-- The worst-case price diameter is three times the width of one leg. -/
theorem diameter_eq_three_widths : legDiameter first last (Set.range leg) width = 3 * (width : ℝ) := by
  have heq : legDiameter first last (Set.range leg) width = (lower : ℝ) :=
    le_antisymm bracket.2 bracket.1
  rw [heq]
  norm_num [lower, width]''')
    return '\n\n'.join(parts + [f'end {name}'])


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
    examples = [r for r in example['records'] if r['mode'] == 'bandes' and (not trial or r['signals'] in
        ([], ['rappel'], ['coupon'], ['rappel', 'coupon']))]
    footer = f'end DufetelleMath.Examples.ArchivedSPXPrimal.Information.{shard}'
    return '\n\n'.join([header, grid('firstGrid', xs), grid('lastGrid', ys), SNAPSHOT_CHECKS,
        *(quote_record(r, len(xs), len(ys)) for r in examples), footer]) + '\n'


def generate_spread_scan(entries, shard, example):
    row1, row2 = example['case']['rows']
    first, last = entries[row1], entries[row2]
    xs, ys = cuts(first, last, 'autocall')
    records = example['records']
    widths = [Fraction(r['width']) for r in records]
    if widths != [Fraction(bp, 10000) for bp in (1, 5, 10, 20)]:
        raise ValueError(f'unexpected spread widths for {shard}')
    if any(r['mode'] != 'bandes' or r['signals'] != list(LEGS) for r in records):
        raise ValueError(f'unexpected spread scan model for {shard}')
    space = f'DufetelleMath.Examples.ArchivedSPXPrimal.Information.{shard}.SpreadScan'
    header = f'''import Examples.ArchivedSPXSignalDiameters.{shard}

/-! Physical price diameter certificates for the four original quote widths. -/

namespace {space}

open MathematicalFinance Optimization DufetelleMath.MeasureTheory _root_.MeasureTheory

local instance (n : ℕ) : MeasurableSpace (Fin n) := ⊤
local instance (n : ℕ) : MeasurableSingletonClass (Fin n) := ⟨fun _ => trivial⟩'''
    return '\n\n'.join([header, *(
        quote_record(r, len(xs), len(ys), name=f'Width{int(10000 * width)}', exact_spread=True)
        for r, width in zip(records, widths, strict=True)
    ), f'end {space}']) + '\n'


def curve_geometry(entries, shard, example, suffix, imported, title):
    row1, row2 = example['case']['rows']
    i, j = 0, row2 - row1
    xs, ys = cuts(entries[row1], entries[row2], 'autocall')
    space = f'DufetelleMath.Examples.ArchivedSPXPrimal.Information.{shard}.{suffix}'
    header = f'''import Examples.ArchivedSPXPrimal.{shard}
import Examples.ArchivedSPXSignalDiameters.{imported}

/-! {title} -/

namespace {space}

open MathematicalFinance Optimization DufetelleMath.MeasureTheory _root_.MeasureTheory
open DufetelleMath.Examples.ArchivedSPXPrimal.{shard}

local instance (n : ℕ) : MeasurableSpace (Fin n) := ⊤
local instance (n : ℕ) : MeasurableSingletonClass (Fin n) := ⟨fun _ => trivial⟩

abbrev first := fixing{i}
abbrev last := fixing{j}

abbrev quotedMarket := market first last'''
    return space, header, xs, ys


def generate_common_curves(entries, shard, example):
    space, header, xs, ys = curve_geometry(entries, shard, example, 'CommonCurves', 'Common',
        'Physical price diameter certificates when both put curves are common.')
    records = [r for r in example['records'] if r['mode'] == 'courbes']
    if [r['signals'] for r in records] != [['coupon'], ['perte']]:
        raise ValueError(f'unexpected common-curve signals for {shard}')
    return '\n\n'.join([header, grid('firstGrid', xs), grid('lastGrid', ys), SNAPSHOT_CHECKS, *(
        quote_record(r, len(xs), len(ys), common_marginals=True) for r in records
    ), f'end {space}']) + '\n'


def generate_control(entries, shard, example):
    space, header, xs, ys = curve_geometry(entries, shard, example, 'Control', 'SeparableControl',
        'The original separable SPX control and its certificate.')
    rec, = example['records']
    if rec['mode'] != 'courbes' or rec['signals'] or Fraction(rec['lower']) != 0:
        raise ValueError(f'unexpected separable control for {shard}')
    nx, ny = len(xs), len(ys)
    rows = row_order(nx, ny, ('false', 'true'))
    if rec['dimensions'] != [len(rows), 2 * nx + 2 * ny + 4 * nx * ny]:
        raise ValueError(f'unexpected control dimensions for {shard}')
    indices = [i for i, _ in rec['dual']]
    if len(set(indices)) != len(indices) or any(not 0 <= i < len(rows) for i in indices):
        raise ValueError(f'invalid control dual rows for {shard}')
    nonzero = '\n'.join(f'  | {rows[i]} => {rat(value)}' for i, value in rec['dual'])
    hi_paths, lo_paths = parse_laws(rec)
    initial, terminal = grids(hi_paths, lo_paths)
    certificate = f'''def payout := signed (separableControl first last)
def upper : ℚ := {rat(rec['upper'])}
def data := outerMarket first last firstGrid.cell lastGrid.cell (fun _ => ()) payout

private abbrev Row := TransportRows Unit Bool (Fin {nx}) (Fin {ny}) Quote Empty

private def multiplier : Row → ℚ
{nonzero}
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multiplier
  rowCap r := ((data.linearProblem.rows r).support (multiplier r)).getD 0
  residualBound := {rat(Fraction(rec['defect']) / 8)}

{SETTINGS}theorem upper_accepted : data.verifyTransportUpper certificate upper = true := by
  decide +kernel

{SETTINGS}theorem control_pieces : ∀ h, (payout h).verifyPieces firstGrid.cell lastGrid.cell = true := by
  decide +kernel'''
    claims = '''theorem price_bound (p q : Model first last) (hcommon : p.SameMarginals q) :
    p.controlPrice - q.controlPrice ≤ (upper : ℝ) := by
  let laws := fun b : Bool => if b then q.canonical else p.canonical
  have hlaws (b : Bool) : (laws b).SameMarginals (laws false) := by
    cases b
    · exact FixingLaw.SameMarginals.refl p.canonical
    · exact hcommon.symm
  have h := outerMarket_bounds_laws first last firstGrid lastGrid (fun (_ : Bool) => ())
    payout (fun _ => false) laws hlaws first_put_pieces last_put_pieces control_pieces upper_accepted
  simpa [laws, payout, signed, Model.controlPrice, Fintype.sum_bool, sub_eq_add_neg, add_comm] using h

theorem physical_gap_zero : high.controlPrice - low.controlPrice = 0 := by
  rw [Model.controlPrice_eq common_marginals, sub_self]

theorem exact_diameter :
    sSup {d : ℝ | ∃ p q : Model first last, p.SameMarginals q ∧ p.controlPrice - q.controlPrice = d} = 0 :=
  separableControl_dependenceDiameter_zero high'''
    return '\n\n'.join([header, grid('firstGrid', xs), grid('lastGrid', ys), PUT_CHECKS, certificate,
        model(rec, 'high', hi_paths, initial), model(rec, 'low', lo_paths, initial),
        common_witness(hi_paths, lo_paths, terminal), claims, f'end {space}']) + '\n'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('archive', type=Path)
    parser.add_argument('--out', type=Path)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument('--counterexample-only', action='store_true')
    mode.add_argument('--spread-scan', action='store_true')
    mode.add_argument('--common-curves', action='store_true')
    mode.add_argument('--separable-controls', action='store_true')
    args = parser.parse_args()
    if args.out is None:
        args.out = Path('Examples/ArchivedSPXSignalDiameters')
        if args.spread_scan:
            args.out /= 'SpreadScan'
        if args.common_curves:
            args.out /= 'CommonCurves'
        if args.separable_controls:
            args.out /= 'Control'
    with ZipFile(args.archive) as source:
        market_rows = arch_read(source, 'marches_v13.json', MARKETS_SHA)['rows']
        if args.spread_scan:
            experiments = arch_read(source, 'spreads_v13.json', SPREADS_SHA)
        else:
            group = 'controle' if args.separable_controls else 'information'
            experiments = [e for e in arch_read(source, 'experiences_v13.json', EXPERIMENTS_SHA)
                           if e['case']['group'] == group]
    by_row = {e['case']['rows'][0]: e for e in experiments}
    args.out.mkdir(parents=True, exist_ok=True)
    for i, shard in enumerate(SHARDS):
        if args.counterexample_only and i != 1:
            continue
        example = by_row[i * 4]
        if args.spread_scan:
            content = generate_spread_scan(market_rows, shard, example)
        elif args.common_curves:
            content = generate_common_curves(market_rows, shard, example)
        elif args.separable_controls:
            content = generate_control(market_rows, shard, example)
        else:
            content = generate_snapshot(i * 4, market_rows, shard, example, args.counterexample_only)
        (args.out / f'{shard}.lean').write_text(content)


if __name__ == '__main__':
    main()
