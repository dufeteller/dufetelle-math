#!/usr/bin/env python3
"""Regenerate the original V12 and V13 bid–ask parity regressions."""

import argparse
from pathlib import Path
from zipfile import ZipFile
from fractions import Fraction as Q

from import_v13_spx_witnesses import MARKETS_SHA, arch_read, rat, vec

SOURCE_SHA = 'f9cc7ff2a35a0406d7c8c18b848fc1332348023057e19e76e521aca310f86f8b'


def vector(values):
    return vec(map(rat, values))


def observations(row):
    strip = dict(zip(row['strikes'], row['bands'], strict=True))
    data = [(strike, Q(call_bid), Q(call_ask), *map(Q, strip[strike]))
            for strike, call_bid, call_ask in row['parity_calls']]
    if len(data) != 5:
        raise ValueError('unexpected number of parity observations')
    return data


def generate(rows):
    data = [observations(row) for row in rows]
    m = len(data)
    terms = [
        'import Foundations.Optimization.AffineLeastSquares\nimport Mathlib.LinearAlgebra.Matrix.Notation\nimport Mathlib.Tactic.FinCases',
        '/-! The exact affine regressions used to normalize the archived V12 and V13 SPX strips. -/',
        'namespace DufetelleMath.Examples.ArchivedSPXParity\n\nopen Optimization.AffineLeastSquares',
    ]
    for i, key in enumerate(('strike', 'callBid', 'callAsk', 'putBid', 'putAsk')):
        grid = vec(vector(d[i] for d in sample).replace('\n', ' ') for sample in data)
        terms.append(f'def {key} : Fin {m} → Fin 5 → ℚ := {grid}')
    for key in ('discount', 'forward'):
        terms.append(f'def {key} : Fin {m} → ℚ := {vector(Q(row[key]) for row in rows)}')
    terms.append(f'''/-- Observed middle price of the call minus the observed middle price of the put. -/
def difference (row : Fin {m}) (i : Fin 5) : ℚ :=
  ((callBid row i + callAsk row i) - (putBid row i + putAsk row i)) / 2

theorem accepted (row : Fin {m}) :
    verify (strike row) (difference row) (discount row * forward row) (-discount row) = true := by
  fin_cases row <;> decide +kernel

theorem positive_normalization (row : Fin {m}) : 0 < discount row ∧ 0 < forward row := by
  fin_cases row <;> decide +kernel

/-- The reported discount and forward give a least-squares fit over all real affine coefficients. -/
theorem optimal (row : Fin {m}) (a b : ℝ) :
    loss (fun i => (strike row i : ℝ)) (fun i => (difference row i : ℝ))
      (discount row * forward row : ℚ) (-discount row : ℚ) ≤
      loss (fun i => (strike row i : ℝ)) (fun i => (difference row i : ℝ)) a b :=
  verify_sound (strike row) (difference row) _ _ (accepted row) a b

example : verify (strike 0) (difference 0) (discount 0 * forward 0 + 1) (-discount 0) = false := by
  decide +kernel

end DufetelleMath.Examples.ArchivedSPXParity''')
    return '\n\n'.join(terms) + '\n'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('v12_archive', type=Path)
    parser.add_argument('v13_archive', type=Path)
    parser.add_argument('out', type=Path)
    args = parser.parse_args()
    with ZipFile(args.v12_archive) as source:
        rows = arch_read(source, 'cotations_rfq.json', SOURCE_SHA)['rows']
    with ZipFile(args.v13_archive) as source:
        rows += arch_read(source, 'marches_v13.json', MARKETS_SHA)['rows']
    args.out.write_text(generate(rows))


if __name__ == '__main__':
    main()
