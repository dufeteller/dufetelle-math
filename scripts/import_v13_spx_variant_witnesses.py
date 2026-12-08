#!/usr/bin/env python3
"""Regenerate the primal price witnesses used by the V13 stress and strike tests."""

import argparse
from pathlib import Path

from import_v13_spx_hedges import load
from import_v13_spx_witnesses import SETTINGS, SHARDS, grids, parse_laws, path_def, rat


def witness(record, label, space):
    (paths,) = parse_laws(record)
    initial, _ = grids(paths)
    value = rat(record['lower'])
    return '\n\n'.join([
        f'namespace {label}\n\nopen {space}.{label}',
        path_def('tree', paths, initial).rstrip(),
        f'''{SETTINGS}theorem accepted : tree.verifyNormalizedMarket quotedMarket = true := by
  decide +kernel

noncomputable def value : ℝ := tree.actualPrice accepted payout

{SETTINGS}theorem actual_value : value = (({value} : ℚ) : ℝ) := by
  rw [value, tree.actualPrice_eq]
  exact_mod_cast (show tree.price payout.valueRat = {value} by decide +kernel)

/-- Direct comparison to the cost of the previously checked hedge. -/
theorem hedge_within_basis_point_fraction : 0 ≤ (cost : ℝ) - value ∧ (cost : ℝ) - value ≤ 1 / 100000 := by
  rw [actual_value]
  constructor
  · exact sub_nonneg.mpr (Rat.cast_le.mpr (sub_nonneg.mp reported_gap.1))
  · have h : (((cost - {value} : ℚ) : ℝ)) ≤ (((1 / 100000 : ℚ) : ℝ)) := Rat.cast_le.mpr reported_gap.2
    simpa only [Rat.cast_sub, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using h

end {label}''',
    ])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('archive', type=Path)
    parser.add_argument('--out', type=Path, default=Path('Examples/ArchivedSPXVariants'))
    args = parser.parse_args()
    _, portfolios, experiments = load(args.archive)
    args.out.mkdir(parents=True, exist_ok=True)
    for i, shard in enumerate(SHARDS):
        parts = [f'''import Examples.ArchivedSPXHedges.{shard}
import DufetelleMath.MathematicalFinance.TwoFixingWitnessPrice

/-! The original physical price witnesses behind the SPX strike and stress tests. -/

open MeasureTheory

namespace DufetelleMath.Examples.ArchivedSPXPrimal.SemiStatic.{shard}.Witnesses

open MathematicalFinance

local instance (n : ℕ) : MeasurableSpace (Fin n) := ⊤
local instance (n : ℕ) : MeasurableSingletonClass (Fin n) := ⟨fun _ => trivial⟩''']
        for order, (entry, experiment) in enumerate(zip(portfolios, experiments, strict=True)):
            case = entry['case']
            if case['rows'][0] // 4 != i or case['group'] == 'historique':
                continue
            label = f'Case{order:03d}'
            space = f'DufetelleMath.Examples.ArchivedSPXPrimal.SemiStatic.{shard}.{label}'
            upper, lower = experiment['records'][:2]
            parts += [f'''namespace {label}

open {space}

def quotedMarket := firstStrip.witnessMarket lastStrip''',
                      witness(upper, 'Upper', space), witness(lower, 'Lower', space), f'end {label}']
        parts.append(f'end DufetelleMath.Examples.ArchivedSPXPrimal.SemiStatic.{shard}.Witnesses')
        (args.out / f'{shard}.lean').write_text('\n\n'.join(parts) + '\n')


if __name__ == '__main__':
    main()
