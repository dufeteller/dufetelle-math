#!/usr/bin/env python3
"""Regenerate the V13 certificates for choosing a held-out SPX put."""

import argparse
from fractions import Fraction
from pathlib import Path
from zipfile import ZipFile

from import_v13_spx_duals import grid, row_order
from import_v13_spx_signal_diameters import SNAPSHOT_CHECKS, model, row_labels
from import_v13_spx_witnesses import MARKETS_SHA, SETTINGS, SHARDS, arch_read, grids, parse_laws, rat, vec

ACQUISITION_SHA = 'b94e2d504509c37e9bdb06cd6efa0cbfe93463c3bd8cc1ce4326636ccf362522'
MENU = [(date, strike) for date in (1, 2) for strike in range(3950, 4900, 100)]
BASE = 'DufetelleMath.Examples.ArchivedSPXPrimal.Information'
GROUP_SIZE = 4


def acquisition_grid(row, barrier):
    forward = Fraction(row['forward'])
    return sorted({Fraction(0), *(Fraction(k) / forward for k in row['strikes']),
                   Fraction(barrier) / forward})


def promised_width(row, strike):
    index = row['strikes'].index(strike)
    if index % 2 != 1 or index + 1 >= len(row['strikes']):
        raise ValueError(f'{strike} is not between two known strikes')
    left, right = (row['bands'][j] for j in (index - 1, index + 1))
    width = max(Fraction(1, 10), Fraction(5, 8) * sum(Fraction(a) - Fraction(b) for b, a in (left, right)))
    return index // 2, width / 4400


def signed_put_dual(record, date, strike, market_row, xs, ys):
    nx, ny = len(xs), len(ys)
    labels = row_labels(nx, ny, 1)
    if record['dimensions'] != [len(labels), 4 * (nx + ny + nx * ny)]:
        raise ValueError(f"unexpected request dimensions {record['dimensions']}")
    dual = {labels[i]: Fraction(value) for i, value in record['dual'] if 0 <= i < len(labels)}
    if len(dual) != len(record['dual']):
        raise ValueError('invalid dual rows')
    signal = '.inr (.inr ())'
    old_signal = '.inr (.inr 0)'
    if old_signal in dual:
        dual[signal] = dual.pop(old_signal)
    # The archive puts this signal on aggregate columns. Lean puts it on paths.
    # A model row is path minus aggregate. Subtract the signal multiplier times
    # the put coefficients from the corresponding zero-right-hand-side rows.
    forward = Fraction(market_row['forward'])
    normalized_strike = Fraction(strike) / forward
    weight = Fraction(market_row['discount']) * forward / 4400
    alpha = dual.get(signal, Fraction(0))

    def adjust(name, amount):
        dual[name] = dual.get(name, Fraction(0)) - amount

    for label, beta in (('false', alpha * weight), ('true', -alpha * weight)):
        if date == 1:
            for i, x in enumerate(xs):
                if x < normalized_strike:
                    adjust(f'.inr (.inl ({label}, .inr ({i}, false)))', beta * normalized_strike)
                    adjust(f'.inr (.inl ({label}, .inr ({i}, true)))', -beta)
        else:
            for j, y in enumerate(ys):
                adjust(f'.inr (.inl ({label}, .inl ({j}, false)))', beta * max(normalized_strike - y, 0))
                if j + 1 < ny:
                    adjust(f'.inr (.inl ({label}, .inl ({j}, true)))', beta * max(normalized_strike - ys[j + 1], 0))
    labels = [signal if label == old_signal else label for label in labels]
    return '\n'.join(f'  | {label} => {rat(dual[label])}' for label in labels if dual.get(label, 0))


def geometry(shard, offset, xs, ys):
    namespace = f'{BASE}.Acquisition.{shard}'
    return '\n\n'.join([f'''import Examples.ArchivedSPXPrimal.{shard}
import Examples.ArchivedSPXAcquisition.Common

/-! Market and cell geometry shared by the twenty put candidates. -/

namespace {namespace}

open MathematicalFinance Optimization DufetelleMath.MeasureTheory _root_.MeasureTheory
open DufetelleMath.Examples.ArchivedSPXPrimal.{shard}

abbrev first := fixing0
abbrev last := fixing{offset}
abbrev quotedMarket := market first last''', grid('firstGrid', xs), grid('lastGrid', ys),
        SNAPSHOT_CHECKS, f'end {namespace}']) + '\n'


def candidate(index, record, date, strike, market_row, xs, ys):
    if record['mode'] != 'bandes' or record['signals'] != [f'{date}/{strike}']:
        raise ValueError(f'unexpected acquisition candidate {date}/{strike}')
    neighbor, width = promised_width(market_row, strike)
    if width != Fraction(record['width']):
        raise ValueError(f'width does not match the retained quotes for {date}/{strike}')
    fixing = 'first' if date == 1 else 'last'
    hi_paths, lo_paths = parse_laws(record)
    initial, _ = grids(hi_paths, lo_paths)
    nonzero = signed_put_dual(record, date, strike, market_row, xs, ys)
    return '\n\n'.join([f'''namespace Put{index:02}

def request : PutRequest := ⟨{'false' if date == 1 else 'true'}, {strike}⟩
def width : ℚ := {rat(width)}
def lower : ℚ := {rat(record['lower'])}
def upper : ℚ := {rat(record['upper'])}

{SETTINGS}theorem width_from_neighbors :
    ({fixing}.puts {neighbor}).strike < request.strike ∧
    request.strike < ({fixing}.puts {neighbor+1}).strike ∧
    width = assumedPutWidth ({fixing}.puts {neighbor}) ({fixing}.puts {neighbor+1}) := by decide +kernel

def data := putRequestProgram first last firstGrid.cell lastGrid.cell request width

private abbrev Row := TransportRows Bool Bool (Fin {len(xs)}) (Fin {len(ys)}) Quote Unit

private def multiplier : Row → ℚ
{nonzero}
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multiplier
  rowCap r := ((data.linearProblem.rows r).support (multiplier r)).getD 0
  residualBound := {rat(Fraction(record['defect']) / 12)}

{SETTINGS}theorem upper_accepted : data.verifyTransportUpper certificate upper = true := by
  decide +kernel

{SETTINGS}theorem request_pieces :
    (request.second = false → ∀ i, (firstGrid.cell i).verifyThreshold (request.normalizedStrike first last) = true) ∧
    (request.second = true → ∀ j, (lastGrid.cell j).verifyThreshold (request.normalizedStrike first last) = true) := by
  decide +kernel''', model(record, 'high', hi_paths, initial), model(record, 'low', lo_paths, initial), f'''{SETTINGS}theorem price_gap : high.price - low.price = (lower : ℝ) := by
  change (modelOfTree highTree high_accepted).price - (modelOfTree lowTree low_accepted).price = _
  simp only [modelOfTree_price, ← Rat.cast_sub]
  exact_mod_cast (show highTree.price (thresholdContract .autocall first last).valueRat -
    lowTree.price (thresholdContract .autocall first last).valueRat = lower by decide +kernel)

{SETTINGS}theorem request_gap : |high.requestPrice request - low.requestPrice request| ≤ (width : ℝ) := by
  change |(modelOfTree highTree high_accepted).requestPrice request -
    (modelOfTree lowTree low_accepted).requestPrice request| ≤ _
  simp only [modelOfTree_requestPrice, ← Rat.cast_sub, ← Rat.cast_abs]
  apply Rat.cast_le.mpr
  decide +kernel

theorem price_bound (p q : Model first last)
    (h : |p.requestPrice request - q.requestPrice request| ≤ (width : ℝ)) :
    p.price - q.price ≤ (upper : ℝ) :=
  putRequestProgram_bounds first last firstGrid lastGrid request width first_put_pieces last_put_pieces
    payout_pieces request_pieces.1 request_pieces.2 upper_accepted p q h

theorem bracket : requestDiameter first last request width ∈ Set.Icc (lower : ℝ) (upper : ℝ) :=
  requestDiameter_bracket request width lower upper high low price_gap request_gap price_bound

end Put{index:02}'''])


def leaf(shard, group, members):
    # Keep the first group’s existing names and name later instances by group.
    space = f' group{group:02}MeasurableSpaceFin' if group else ''
    singleton = f' group{group:02}MeasurableSingletonClassFin' if group else ''
    namespace = f'{BASE}.Acquisition.{shard}'
    return '\n\n'.join([f'''import Examples.ArchivedSPXAcquisition.{shard}.Geometry

/-! Exact dual bounds and physical witnesses for the held-out SPX put requests. -/

namespace {namespace}

open MathematicalFinance Optimization DufetelleMath.MeasureTheory _root_.MeasureTheory

local instance{space} (n : ℕ) : MeasurableSpace (Fin n) := ⊤
local instance{singleton} (n : ℕ) : MeasurableSingletonClass (Fin n) := ⟨fun _ => trivial⟩''', *members,
        f'end {namespace}']) + '\n'


def observed_rows(nx, ny, date, neighbor):
    labels = row_order(nx, ny, ('()',))
    injections = ['.inl', '.inr']
    offset = 2 + 2 * nx - 1
    for leg, injection in enumerate(injections):
        for k in range(11):
            labels[offset + 11 * leg + k] = f'.inl ((), .inr (.inr (.inl ({injection} ⟨{k}, _⟩))))'
    labels.insert(offset + 11 * (date - 1) + neighbor + 1, '.inl ((), .inr (.inr (.inr ())))')
    return labels


def observed_sign(record, labels, nx, ny, *, upper):
    mode, name, sign = ('haut', 'High', 'false') if upper else ('bas', 'Low', 'true')
    if record['mode'] != mode or record['signals'] or record['dimensions'] != [len(labels), 2 * (nx + ny + nx * ny)]:
        raise ValueError(f'unexpected acquisition reply {mode}')
    dual = {labels[i]: Fraction(value) for i, value in record['dual'] if 0 <= i < len(labels)}
    if len(dual) != len(record['dual']):
        raise ValueError(f'invalid acquisition reply dual rows for {mode}')
    nonzero = '\n'.join(f'  | {label} => {rat(dual[label])}' for label in labels if dual.get(label, 0))
    paths, = parse_laws(record)
    initial, _ = grids(paths)
    signed_price = 'p.price' if upper else '-p.price'
    cast_sign = '' if upper else '  rw [← Rat.cast_neg]\n'
    signed_path = '' if upper else '-'
    bound_body = 'simpa only [Model.canonical, FixingLaw.canonical_price, Model.price] using h'
    if not upper:
        bound_body = ('rw [FixingLaw.price_scale, Rat.cast_neg, Rat.cast_one, neg_one_mul] at h\n  '
                      + bound_body)
    witness_price = 'witness.price' if upper else '-witness.price'
    change_price = '(modelOfTree witnessTree witness_accepted).price'
    if not upper:
        change_price = '-' + change_price
    return '\n\n'.join([f'''namespace {name}

def payout := signed (thresholdContract .autocall first last) {sign}
def attained : ℚ := {rat(record['lower'])}
def bound : ℚ := {rat(record['upper'])}
def data := putReplyProgram first last firstGrid.cell lastGrid.cell request bid ask payout

private abbrev Row := TransportRows Unit Unit (Fin {nx}) (Fin {ny}) ReplyQuote Empty

private def multiplier : Row → ℚ
{nonzero}
  | _ => 0

def certificate : UpperCertificate Row ℚ where
  multiplier := multiplier
  rowCap r := ((data.linearProblem.rows r).support (multiplier r)).getD 0
  residualBound := {rat(Fraction(record['defect']) / 6)}

{SETTINGS}theorem upper_accepted : data.verifyTransportUpper certificate bound = true := by
  decide +kernel''', model(record, 'witness', paths, initial), f'''{SETTINGS}theorem witness_receives_quote :
    (request.replyBand first last bid ask).toReal.Contains (witness.normalizedRequestPrice request) := by
  change (request.replyBand first last bid ask).toReal.Contains
    ((modelOfTree witnessTree witness_accepted).normalizedRequestPrice request)
  rw [modelOfTree_normalizedRequestPrice _ _ _ weight_ne_zero]
  exact (by
    constructor <;> apply Rat.cast_le.mpr <;> decide +kernel)

{SETTINGS}theorem witness_signed_price : {witness_price} = (attained : ℝ) := by
  change {change_price} = _
  rw [modelOfTree_price]
{cast_sign}  exact_mod_cast (show {signed_path}witnessTree.price
    (thresholdContract .autocall first last).valueRat = attained by decide +kernel)

theorem witness_mem : witness.price ∈ replyPrices first last request bid ask :=
  ⟨witness, witness_receives_quote, rfl⟩

theorem price_bound (p : Model first last)
    (hquote : (request.replyBand first last bid ask).toReal.Contains (p.normalizedRequestPrice request)) :
    {signed_price} ≤ (bound : ℝ) := by
  have h := putReplyProgram_bounds first last firstGrid lastGrid request bid ask payout
    first_put_pieces last_put_pieces (payout_pieces {sign})
    request_pieces.1 request_pieces.2 upper_accepted p hquote
  {'change p.canonical.price (thresholdContract .autocall first last) ≤ _ at h' if upper else 'change p.canonical.price ((thresholdContract .autocall first last).scale (-1)) ≤ _ at h'}
  {bound_body}

end {name}'''])


def observed(shard, entry, rows, xs, ys):
    index = entry['choice']
    date, strike = MENU[index]
    row = rows[entry['case']['rows'][date - 1]]
    neighbor, width = promised_width(row, strike)
    bid, ask = map(Fraction, entry['received'])
    if [bid, ask] != list(map(Fraction, row['bands'][2 * neighbor + 1])):
        raise ValueError('observed reply does not match the archived put')
    if not entry['condition'] or not 0 <= (ask - bid) / 4400 <= width:
        raise ValueError('observed spread exceeds the promised width')
    labels = observed_rows(len(xs), len(ys), date, neighbor)
    namespace = f'{BASE}.Acquisition.{shard}.Observed'
    section = f'''import Examples.ArchivedSPXAcquisition.{shard}.Group{index // GROUP_SIZE:02}
import Examples.ArchivedSPXAcquisition.Reply

/-! Observed bid and ask, with a price interval on the continuous market. -/

namespace {namespace}

open MathematicalFinance Optimization DufetelleMath.MeasureTheory _root_.MeasureTheory Set

local instance (n : ℕ) : MeasurableSpace (Fin n) := ⊤
local instance (n : ℕ) : MeasurableSingletonClass (Fin n) := ⟨fun _ => trivial⟩

abbrev request := Put{index:02}.request
abbrev request_pieces := Put{index:02}.request_pieces

def bid : ℚ := {rat(bid)}
def ask : ℚ := {rat(ask)}

theorem weight_ne_zero : request.weight first last ≠ 0 := by decide +kernel

theorem observed_spread_within_promise : 0 ≤ (ask - bid) / 4400 ∧
    (ask - bid) / 4400 ≤ Put{index:02}.width := by decide +kernel'''
    claims = '''theorem physical_price_interval (x : ℝ) (hx : x ∈ replyPrices first last request bid ask) :
    x ∈ Icc (-(Low.bound : ℝ)) (High.bound : ℝ) := by
  obtain ⟨p, hobs, rfl⟩ := hx
  exact ⟨neg_le.mp (Low.price_bound p hobs), High.price_bound p hobs⟩

/-- The spread of all admissible prices after the observed reply, bracketed by
both witness prices and both signed outer bounds. -/
theorem observed_diameter :
    sSup (replyPrices first last request bid ask) - sInf (replyPrices first last request bid ask) ∈
      Icc ((High.attained : ℝ) + (Low.attained : ℝ)) ((High.bound : ℝ) + (Low.bound : ℝ)) := by
  have h := replyDiameter_bracket request bid ask High.witness Low.witness High.witness_mem Low.witness_mem
    (-Low.bound) High.bound (fun x hx => (physical_price_interval x hx).2)
    (fun x hx => by simpa only [Rat.cast_neg] using (physical_price_interval x hx).1)
  have hlo : Low.witness.price = -(Low.attained : ℝ) := neg_eq_iff_eq_neg.mp Low.witness_signed_price
  simpa only [High.witness_signed_price, hlo, Rat.cast_neg, sub_neg_eq_add] using h

/-- The gap between the inner and outer width bounds is below 0.1 basis point. -/
theorem observed_width_gap : High.bound + Low.bound - (High.attained + Low.attained) < 1 / 100000 := by
  decide +kernel'''
    return '\n\n'.join([section, *(observed_sign(entry[key], labels, len(xs), len(ys), upper=hi)
        for key, hi in (('low', False), ('high', True))), claims, f'end {namespace}']) + '\n'


def ranking(shard, entry):
    namespace = f'{BASE}.Acquisition.{shard}'
    baseline = f'{BASE}.{shard}.LegsNone'
    records = entry['ranking']
    picked = entry['choice']
    if not 0 <= picked < len(MENU):
        raise ValueError('invalid selected request')
    lows = [Fraction(record['lower']) for record in records]
    highs = [Fraction(record['upper']) for record in records]
    regret = Fraction(entry['regret'])
    if highs[picked] != min(highs) or regret != highs[picked] - min(lows) or not regret < Fraction(1, 10**10):
        raise ValueError(f'wrong archived ranking in {shard}')
    imported = '\n'.join(f'import Examples.ArchivedSPXAcquisition.{shard}.Group{i:02}'
                         for i in range(len(MENU) // GROUP_SIZE))
    def coordinates(name):
        return vec(f'Put{i:02}.{name}' for i in range(len(MENU)))

    candidate_checks = '\n'.join(f'  · exact Put{i:02}.bracket' for i in range(len(MENU)))

    return f'''{imported}
import Examples.ArchivedSPXAcquisition.{shard}.Observed
import Examples.ArchivedSPXSignalDiameters.{shard}
import Mathlib.Tactic.FinCases

/-! Verified regret of the put request selected before seeing its quote. -/

namespace {namespace}

open Set

def requests : Fin 20 → PutRequest := {coordinates('request')}
def widths : Fin 20 → ℚ := {coordinates('width')}
def lowerBounds : Fin 20 → ℚ := {coordinates('lower')}
def upperBounds : Fin 20 → ℚ := {coordinates('upper')}
def chosen : Fin 20 := {picked}
def regret : ℚ := {rat(regret)}

/-- The extra constraint concerns exactly the put selected before the reply. -/
theorem observed_is_chosen : Observed.request = requests chosen := rfl

noncomputable def diameters (i : Fin 20) : ℝ := requestDiameter first last (requests i) (widths i)

{SETTINGS}theorem candidate_bounds (i : Fin 20) :
    diameters i ∈ Icc (lowerBounds i : ℝ) (upperBounds i : ℝ) := by
  fin_cases i
{candidate_checks}

{SETTINGS}theorem chosen_upper_minimal : ∀ i : Fin 20, upperBounds chosen ≤ upperBounds i := by
  decide +kernel

{SETTINGS}theorem chosen_regret : diameters chosen - sInf (range diameters) ≤ (regret : ℝ) := by
  apply requestRegret_le diameters lowerBounds chosen (upperBounds chosen) regret (candidate_bounds chosen).2
    (fun c => (candidate_bounds c).1)
  exact (by decide +kernel : ∀ i : Fin 20, upperBounds chosen - lowerBounds i ≤ regret)

/-- The selected request's regret is strictly below one millionth of a basis point. -/
theorem regret_lt_millionth_basis_point : diameters chosen - sInf (range diameters) < 1 / 10^10 := by
  refine chosen_regret.trans_lt ?_
  norm_num [regret]

/-- The worst price diameter with the retained quotes and no additional request. -/
noncomputable def noRequestDiameter : ℝ :=
  legDiameter first last (range {baseline}.leg) {baseline}.width

{SETTINGS}/-- No candidate can reduce the worst diameter by one millionth of a basis point. -/
theorem worst_reduction_lt_millionth_basis_point (i : Fin 20) :
    noRequestDiameter - diameters i < 1 / 10^10 := by
  have hbase : noRequestDiameter ≤ ({baseline}.upper : ℝ) :=
    {baseline}.bracket.2
  have hlow := (candidate_bounds i).1
  have hgap : ∀ j : Fin 20, {baseline}.upper - lowerBounds j < 1 / 10^10 := by
    decide +kernel
  have hgapReal : ({baseline}.upper : ℝ) - (lowerBounds i : ℝ) < 1 / 10^10 := by
    have hcast : (({baseline}.upper - lowerBounds i : ℚ) : ℝ) < ((1 / 10^10 : ℚ) : ℝ) :=
      Rat.cast_lt.mpr (hgap i)
    push_cast at hcast
    exact hcast
  linarith only [hbase, hlow, hgapReal]

end {namespace}
'''


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('archive', type=Path)
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    with ZipFile(args.archive) as z:
        rows = arch_read(z, 'marches_v13.json', MARKETS_SHA)['rows']
        entries = arch_read(z, 'acquisition_v13.json', ACQUISITION_SHA)
    for shard, entry in zip(SHARDS, entries, strict=True):
        i, j = entry['case']['rows']
        if entry['case'] != dict(rows=[i, j], book='autocall', step=2, candidates=[list(x) for x in MENU]):
            raise ValueError(f'unexpected acquisition experiment in {shard}')
        xs, ys = acquisition_grid(rows[i], 4400), acquisition_grid(rows[j], 3960)
        target = args.output / shard
        target.mkdir(parents=True, exist_ok=True)
        (target / 'Geometry.lean').write_text(geometry(shard, j - i, xs, ys))
        members = [candidate(k, record, date, strike, rows[(i, j)[date-1]], xs, ys)
                   for k, ((date, strike), record) in enumerate(zip(MENU, entry['ranking'], strict=True))]
        for group, start in enumerate(range(0, len(MENU), GROUP_SIZE)):
            (target / f'Group{group:02}.lean').write_text(leaf(shard, group, members[start:start + GROUP_SIZE]))
        (target / 'Observed.lean').write_text(observed(shard, entry, rows, xs, ys))
        (args.output / f'{shard}.lean').write_text(ranking(shard, entry))


if __name__ == '__main__':
    main()
