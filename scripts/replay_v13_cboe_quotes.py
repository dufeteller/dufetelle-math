#!/usr/bin/env python3
"""Replay the observable market inputs in V13 §§42 and 44 from Cboe's public sample."""

import argparse
import csv
import datetime as dt
from fractions import Fraction
import hashlib
import io
import json
from pathlib import Path
from zipfile import ZipFile
from zoneinfo import ZoneInfo

from import_v13_spx_witnesses import rat, vec


STEM = 'UnderlyingOptionsIntervals_3600sec_calcs_oi_2023-09-21'
CSV_SHA256 = '3d49bf4f9551c0f3ac84d546acc56c5b94d4bb768540c6fb36b5c194ca125eb3'
TIMES = ('10:30', '11:30', '12:30', '13:30', '14:30', '15:30', '16:15')
PARITY_STRIKES = range(4200, 4601, 50)
FIT_STRIKES = (4000, 4400, 4800)
CONTROL_STRIKES = tuple(k for k in range(3900, 4901, 50) if k not in FIT_STRIKES)
Q = Fraction


def quote_rows(raw, expiration='2/16/2024'):
    found = {time: {} for time in TIMES}
    for row in csv.DictReader(io.StringIO(raw.decode('utf-8'))):
        if (row['underlying_symbol'], row['root'], row['expiration']) != ('^SPX', 'SPX', expiration):
            continue
        date, time = row['quote_datetime'].split()
        if date != '9/21/2023' or time not in found:
            raise ValueError(f"unexpected SPX quote timestamp {row['quote_datetime']}")
        if not all(row[field] for field in ('bid', 'ask', 'bid_size', 'ask_size')):
            continue
        bid, ask = Q(row['bid']), Q(row['ask'])
        if not (0 < bid <= ask and int(row['bid_size']) > 0 and int(row['ask_size']) > 0):
            continue
        key = (row['option_type'], Q(row['strike']))
        if key in found[time]:
            raise ValueError(f'duplicate valid SPX quote at {time} for {key}')
        found[time][key] = (bid, ask)
    return found


def fit_parity(rows):
    differences = []
    for strike in PARITY_STRIKES:
        call_bid, call_ask = rows['C', strike]
        put_bid, put_ask = rows['P', strike]
        differences.append((call_bid + call_ask - put_bid - put_ask) / 2)
    count = len(differences)
    sum_k = sum(PARITY_STRIKES)
    sum_kk = sum(k * k for k in PARITY_STRIKES)
    sum_y = sum(differences)
    sum_ky = sum(k * y for k, y in zip(PARITY_STRIKES, differences, strict=True))
    slope = (count * sum_ky - sum_k * sum_y) / (count * sum_kk - sum_k**2)
    intercept = (sum_y - slope * sum_k) / count
    for k in PARITY_STRIKES:
        call_bid, call_ask = rows['C', k]
        put_bid, put_ask = rows['P', k]
        if not call_bid - put_ask <= intercept + slope * k <= call_ask - put_bid:
            raise ValueError(f'parity fit outside its quote band at strike {k}')
    if not intercept > 0 or not slope < 0:
        raise ValueError('nonpositive parity normalization')
    return intercept, -slope


def interpolate_put(rows, strike):
    puts = {k: band for (kind, k), band in rows.items() if kind == 'P'}
    below = max(k for k in puts if k <= strike)
    above = min(k for k in puts if strike <= k)
    if below == above:
        return below, puts[below], above, puts[above], puts[above]
    weight = (strike - below) / (above - below)
    band = tuple((1 - weight) * left + weight * right
                 for left, right in zip(puts[below], puts[above], strict=True))
    return below, puts[below], above, puts[above], band


def act365f(time, day):
    zone = ZoneInfo('America/New_York')
    hour, minute = map(int, time.split(':'))
    start = dt.datetime(2023, 9, 21, hour, minute, tzinfo=zone)
    fixing = dt.datetime.combine(day, dt.time(9, 30), tzinfo=zone)
    elapsed = fixing.astimezone(dt.timezone.utc) - start.astimezone(dt.timezone.utc)
    return Q(elapsed.days * 86400 + elapsed.seconds, 365 * 86400)


def replay(raw):
    reports = []
    for time, quotes in quote_rows(raw).items():
        intercept, discount = fit_parity(quotes)
        forward = intercept / discount
        neighbors = [interpolate_put(quotes, ratio * forward) for ratio in (Q(9, 10), Q(11, 10))]
        bands = [tuple(x / intercept for x in result[4]) for result in neighbors]
        report = {
            'time_et': time,
            'intercept': intercept,
            'discount': discount,
            'forward': forward,
            'parity': [(quotes['C', k], quotes['P', k]) for k in PARITY_STRIKES],
            'interpolation_neighbors': [result[:4] for result in neighbors],
            'interpolated_put_bands': bands,
            'fit_puts': [quotes['P', k] for k in FIT_STRIKES],
            'normalized_fit_puts': [(k / forward, *(x / intercept for x in quotes['P', k]))
                                    for k in FIT_STRIKES],
            'control_puts': [(k, *quotes['P', k]) for k in CONTROL_STRIKES],
            'act365f': [act365f(time, day) for day in (
                dt.date(2023, 10, 16), dt.date(2023, 12, 1), dt.date(2024, 2, 16))],
        }
        reports.append(report)
    baseline = [sum(band) / 2 for band in reports[0]['interpolated_put_bands']]
    for report in reports:
        report['mid_changes_bp'] = [10000 * (sum(band) / 2 - ref)
                                    for band, ref in zip(report['interpolated_put_bands'], baseline, strict=True)]
    return reports


def lean_vector(values):
    return vec(rat(x) for x in values).replace('\n', ' ')


def generate_lean(reports):
    terms = [
        'import Foundations.Optimization.AffineLeastSquares\nimport Mathlib.LinearAlgebra.Matrix.Notation\nimport Mathlib.Tactic.FinCases',
        '/-! Exact replay of the Cboe quote inputs of V13 §§42 and 44.\n\n'
        f'CSV SHA-256 {CSV_SHA256}\n'
        'Regenerate with scripts/replay_v13_cboe_quotes.py.\n-/',
        'namespace DufetelleMath.Examples.V13CboeQuoteInputs\n\nopen Optimization.AffineLeastSquares',
        f'def strikes : Fin 9 → ℚ := {lean_vector(PARITY_STRIKES)}',
    ]
    for name, side, endpoint in (('callBid', 0, 0), ('callAsk', 0, 1), ('putBid', 1, 0), ('putAsk', 1, 1)):
        values = vec(lean_vector(row['parity'][i][side][endpoint] for i in range(9)) for row in reports)
        terms.append(f'def {name} : Fin 7 → Fin 9 → ℚ := {values}')
    for key in ('intercept', 'discount', 'forward'):
        terms.append(f'def {key} : Fin 7 → ℚ := {lean_vector(row[key] for row in reports)}')
    for prefix, position in (('left', 0), ('right', 2)):
        values = vec(lean_vector(record[position] for record in row['interpolation_neighbors']) for row in reports)
        terms.append(f'def {prefix}Strike : Fin 7 → Fin 2 → ℚ := {values}')
        for suffix, endpoint in (('Bid', 0), ('Ask', 1)):
            values = vec(lean_vector(record[position + 1][endpoint] for record in row['interpolation_neighbors'])
                         for row in reports)
            terms.append(f'def {prefix}{suffix} : Fin 7 → Fin 2 → ℚ := {values}')
    terms.append(f'def listedStrikes : Fin 3 → ℚ := {lean_vector(FIT_STRIKES)}')
    for suffix, endpoint in (('Bid', 0), ('Ask', 1)):
        values = vec(lean_vector(band[endpoint] for band in row['fit_puts']) for row in reports)
        terms.append(f'def listedPut{suffix} : Fin 7 → Fin 3 → ℚ := {values}')
    # Rounded columns as printed in the manuscript, in basis points.
    published = [('0', '0'), ('1.071', '1.468'), ('-0.410', '-0.566'),
                 ('-3.689', '-1.861'), ('-1.443', '-0.229'), ('1.877', '0.239'), ('4.940', '1.619')]
    terms.append('def publishedChange : Fin 7 → Fin 2 → ℚ := ' +
                 vec(lean_vector(map(Q, row)) for row in published))
    terms.append('''def parityMid (row : Fin 7) (j : Fin 9) : ℚ :=
  ((callBid row j + callAsk row j) - (putBid row j + putAsk row j)) / 2

theorem parity_fit (row : Fin 7) :
    verify strikes (parityMid row) (intercept row) (-discount row) = true := by
  fin_cases row <;> decide +kernel

theorem parity_compatible (row : Fin 7) (j : Fin 9) :
    intercept row - discount row * strikes j ∈
      Set.Icc (callBid row j - putAsk row j) (callAsk row j - putBid row j) := by
  fin_cases row <;> fin_cases j <;> decide +kernel

theorem positive_normalization (row : Fin 7) :
    0 < discount row ∧ 0 < forward row ∧ forward row = intercept row / discount row := by
  fin_cases row <;> decide +kernel

def moneyness : Fin 2 → ℚ := ![9/10, 11/10]

def interpolatedMid (row : Fin 7) (j : Fin 2) : ℚ :=
  let left := (leftBid row j + leftAsk row j) / 2
  let right := (rightBid row j + rightAsk row j) / 2
  let weight := (moneyness j * forward row - leftStrike row j) /
    (rightStrike row j - leftStrike row j)
  ((1 - weight) * left + weight * right) / intercept row

theorem interpolation_bracket (row : Fin 7) (j : Fin 2) :
    leftStrike row j ≤ moneyness j * forward row ∧
      moneyness j * forward row ≤ rightStrike row j := by
  fin_cases row <;> fin_cases j <;> decide +kernel

def replayChange (row : Fin 7) (j : Fin 2) : ℚ :=
  10000 * (interpolatedMid row j - interpolatedMid 0 j)

theorem printed_changes (row : Fin 7) (j : Fin 2) :
    (row ≠ 2 ∨ j ≠ 1) →
      |replayChange row j - publishedChange row j| ≤ 1/2000 := by
  fin_cases row <;> fin_cases j <;> decide +kernel

/-- The high-strike quote at 12:30 has a positive, approximately 0.566 bp
change in the public sample, and the V13 table prints a negative change. -/
theorem midday_high_strike_sign :
    0 < replayChange 2 1 ∧
      |replayChange 2 1 - (566:ℚ)/1000| ≤ 1/2000 ∧ publishedChange 2 1 < 0 := by
  decide +kernel

def normalizedListedStrike (row : Fin 7) (j : Fin 3) : ℚ := listedStrikes j / forward row

def normalizedListedPremium (row : Fin 7) (j : Fin 3) : ℚ :=
  (listedPutBid row j + listedPutAsk row j) / (2 * intercept row)

theorem listed_normalization (row : Fin 7) (j : Fin 3) :
    0 < normalizedListedStrike row j ∧
      normalizedListedPremium row j ∈
        Set.Icc (listedPutBid row j / intercept row) (listedPutAsk row j / intercept row) := by
  fin_cases row <;> fin_cases j <;> decide +kernel

example : verify strikes (parityMid 0) (intercept 0 + 1) (-discount 0) = false := by
  decide +kernel

end DufetelleMath.Examples.V13CboeQuoteInputs''')
    return '\n\n'.join(terms) + '\n'


def read_public_csv(archive):
    with ZipFile(archive) as outer:
        inner_bytes = outer.read(f'OptionQuotes_Sample/{STEM}.zip')
    with ZipFile(io.BytesIO(inner_bytes)) as inner:
        raw = inner.read(f'{STEM}/{STEM}.csv')
    digest = hashlib.sha256(raw).hexdigest()
    if digest != CSV_SHA256:
        raise ValueError(f'Unexpected source CSV SHA-256 {digest}')
    return raw


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('archive', type=Path, help='public Option Quotes ZIP from Cboe DataShop')
    parser.add_argument('--lean', type=Path, help='write the Lean certificate')
    args = parser.parse_args()
    raw = read_public_csv(args.archive)
    reports = replay(raw)
    if args.lean:
        args.lean.write_text(generate_lean(reports), encoding='utf-8')
    else:
        print(json.dumps({'csv_sha256': CSV_SHA256, 'snapshots': reports}, indent=2, default=str))


if __name__ == '__main__':
    main()
