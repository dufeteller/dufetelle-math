#!/usr/bin/env python3
"""Regenerate the archived RFQ intervals for the quotes that were actually revealed."""

import argparse
from pathlib import Path
from zipfile import ZipFile

from import_v12_rfq_ranking import Q, RUNS_SHA, SOURCE_SHA, arch_read, atomic_law, rat, vec, vector
from import_v13_spx_witnesses import SETTINGS


def signed_hedge(name, record, old, queried):
    cash, slope, *positions = record['hedges'][0]
    keys = sorted([*old, *queried])
    by_strike = dict(zip(keys, map(Q, positions), strict=True))
    pos_old = vector(by_strike[k] for k in old)
    pos_query = vector(by_strike.get(k, Q(0)) for k in range(3950, 4900, 100))
    law = record['laws'][0]
    return '\n\n'.join([
        atomic_law(name + 'Law', law, len(law)),
        f'''def {name} : TerminalPriceCertificate (Fin 11 ⊕ Fin 10) (Fin {len(law)}) where
  hedge := ⟨{rat(cash)}, {rat(slope)}, Sum.elim {pos_old} {pos_query}, Empty.elim⟩
  law := {name}Law
  lower := {rat(record['lower'])}
  upper := {rat(record['upper'])}''',
    ])


def stage_text(stage, row, name, suffix):
    renamed = f'DufetelleMath.Examples.ArchivedRFQRanking.{suffix}.{name}'
    rank = f'{renamed}.Budget{stage["budget"]}'
    old = row['strikes'][::2]
    n = stage['budget']
    interval_lo, interval_hi = map(rat, stage['online'])
    post_width = rat(stage['post_width'])
    df = Q(row['discount'])
    quotes = [tuple(Q(v) / (1000 * df) for v in pair) for pair in row['bands'][1::2]]
    return '\n\n'.join([
        f'''namespace {name}Budget{n}

open {renamed}

def bid : Fin 10 → ℚ := {vector(a for a, _ in quotes)}
def ask : Fin 10 → ℚ := {vector(b for _, b in quotes)}

def observed : RationalOneFixingMarket (Fin 11 ⊕ Fin 10) :=
  market.afterReply {rank}.chosen strikes bid ask''',
        signed_hedge('upper', stage['max'], old, stage['selected']),
        signed_hedge('lower', stage['min'], old, stage['selected']),
        f'''{SETTINGS}theorem upper_accepted : upper.verify observed book 1 grid.cell = true := by
  decide +kernel

{SETTINGS}theorem lower_accepted : lower.verify observed book (-1) grid.cell = true := by
  decide +kernel

/-- The direct bounds hold on the entire observed market. -/
theorem price_mem_direct (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc (-(lower.upper : ℝ)) (upper.upper : ℝ) := by
  have hu := (upper.verify_sound observed book 1 grid.cell grid.partition rfl upper_accepted).2 μ
  have hl := (lower.verify_sound observed book (-1) grid.cell grid.partition rfl lower_accepted).2 μ
  simp only [Rat.cast_one, Rat.cast_neg, one_mul, neg_one_mul] at hu hl
  exact ⟨neg_le.mp hl, hu⟩

/-- Both sides of the reported interval are close to actually attained prices. -/
theorem direct_width_bracket :
    upper.upper + lower.upper = {post_width} ∧
      upper.upper + lower.upper - (upper.lower + lower.lower) ≤ 2 / 10000000 := by
  decide +kernel

theorem exists_physical_extreme_witnesses : ∃ p q : observed.toReal.Law,
    observed.toReal.price p book.value - observed.toReal.price q book.value =
      ((upper.lower + lower.lower : ℚ) : ℝ) := by
  obtain ⟨p, hp⟩ := (upper.verify_sound observed book 1 grid.cell grid.partition rfl upper_accepted).1
  obtain ⟨q, hq⟩ := (lower.verify_sound observed book (-1) grid.cell grid.partition rfl lower_accepted).1
  simp only [Rat.cast_one, Rat.cast_neg, one_mul, neg_one_mul] at hp hq
  refine ⟨p, q, ?_⟩
  rw [Rat.cast_add]
  linarith

theorem online_bounds_exact : {rank}.certificate.replyBounds market bid ask =
    ({interval_lo}, {interval_hi}) := by
  decide +kernel

/-- The original precomputed hedge accepts these replies whether or not they
are as narrow as those promised during the request selection. -/
theorem price_mem_online (μ : observed.toReal.Law) :
    observed.toReal.price μ book.value ∈ Icc
      (({interval_lo} : ℚ) : ℝ) (({interval_hi} : ℚ) : ℝ) := by
  have h := (market.afterReply_admissible_iff {rank}.chosen strikes bid ask μ.val).mp μ.property
  let ν : market.toReal.Law := ⟨μ.val, h.1⟩
  have he := {rank}.certificate.price_mem_replyBounds market book {rank}.chosen strikes bid ask
    grid.cell grid.partition rfl ν {rank}.accepted (by decide +kernel) h.2
  rw [online_bounds_exact] at he
  exact he

end {name}Budget{n}''',
    ])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('archive', type=Path)
    parser.add_argument('--out', type=Path, default=Path('Examples/ArchivedRFQReplies'))
    parser.add_argument('--first-run-only', action='store_true')
    args = parser.parse_args()
    with ZipFile(args.archive) as source:
        panel = arch_read(source, 'cotations_rfq.json', SOURCE_SHA)['rows']
        runs = arch_read(source, 'resultats_rfq.json', RUNS_SHA)['runs']
    args.out.mkdir(parents=True, exist_ok=True)
    for i, row in enumerate(panel):
        if args.first_run_only and i > 0:
            break
        suffix = f'Row{i:02d}'
        header = f'''import Examples.ArchivedRFQRanking.{suffix}
import DufetelleMath.MathematicalFinance.OneFixingOnlineQuote
import DufetelleMath.MathematicalFinance.OneFixingSignedExtremum

/-! Generated from the V12 archive of historical quote replies, source row {i}. -/

open Set

namespace DufetelleMath.Examples.ArchivedRFQReplies.{suffix}

open MathematicalFinance Probability DufetelleMath.MeasureTheory'''
        blocks = []
        for run in (r for r in runs if r['row'] == i):
            protocol = 'Neighbors' if run['protocol'] == 'voisins_125' else 'Fixed'
            name = f"Run{run['book'].capitalize()}{protocol}"
            blocks.extend(stage_text(stage, row, name, suffix) for stage in run['stages'])
            if args.first_run_only:
                break
        footer = f'end DufetelleMath.Examples.ArchivedRFQReplies.{suffix}'
        (args.out / f'{suffix}.lean').write_text('\n\n'.join([header, *blocks, footer]) + '\n')


if __name__ == '__main__':
    main()
