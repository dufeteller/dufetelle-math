#!/usr/bin/env python3
"""Regenerate the adverse common reply and its physical witnesses from V13."""

import argparse
from fractions import Fraction
from pathlib import Path
from zipfile import ZipFile

from import_v13_spx_witnesses import MARKETS_SHA, SETTINGS, SHARDS, arch_read, grids, parse_laws, path_def, rat, vec

REPLIES_SHA = "a4374d821053b33666886e518c3ab14d1d4817ac12e750b4be6c5d9b2031d4db"
SIGNALS = ("rappel", "coupon", "perte")


def certified_path(name, law):
    return path_def(name, law, grids(law)[0]).rstrip() + f"""

{SETTINGS}theorem {name}_accepted : {name}.verifyNormalizedMarket quotedMarket = true := by
  decide +kernel

noncomputable def {name}Model : Model fixing0 fixing2 := modelOfTree {name} {name}_accepted"""


def branch_source(index, record):
    names = f"lo{index}", f"hi{index}"
    laws = []
    for key, name, mode in zip(("low", "high"), names, ("bas", "haut"), strict=True):
        entry = record[key]
        if entry["mode"] != mode or entry["signals"] or Fraction(entry["width"]) != Fraction(1, 2000):
            raise ValueError(f"unexpected optimization result for common reply {index}")
        law, = parse_laws(entry)
        laws.append(certified_path(name, law))
    low, high = names
    raw_low = rat(-Fraction(record["low"]["lower"]))
    raw_high = rat(record["high"]["lower"])
    laws.append(f"""{SETTINGS}theorem covered{index} : ∀ i : Fin 3, i ≠ {index} →
    InReply (center i) ({low}.price (signalContract fixing0 fixing2 i).valueRat) ∧
      InReply (center i) ({high}.price (signalContract fixing0 fixing2 i).valueRat) := by
  decide +kernel

{SETTINGS}theorem archived_prices{index} :
    {low}.price (thresholdContract .autocall fixing0 fixing2).valueRat = {raw_low} ∧
      {high}.price (thresholdContract .autocall fixing0 fixing2).valueRat = {raw_high} := by
  decide +kernel

theorem separated{index} : (1 / 500 : ℝ) < {high}Model.price - {low}Model.price := by
  have h : (1 / 500 : ℚ) < ({raw_high} : ℚ) - ({raw_low} : ℚ) := by decide +kernel
  rw [show {high}Model.price = ({high}.price (thresholdContract .autocall fixing0 fixing2).valueRat : ℝ)
    from modelOfTree_price {high} {high}_accepted,
    show {low}Model.price = ({low}.price (thresholdContract .autocall fixing0 fixing2).valueRat : ℝ)
    from modelOfTree_price {low} {low}_accepted, archived_prices{index}.1, archived_prices{index}.2]
  exact cast_price_gap _ _ h""")
    return "\n\n".join(laws)


def remainder(shard):
    return f"""noncomputable def low : Fin 3 → Model fixing0 fixing2 := ![lo0Model, lo1Model, lo2Model]
noncomputable def high : Fin 3 → Model fixing0 fixing2 := ![hi0Model, hi1Model, hi2Model]

/-- The same certified reply defeats every budget-two policy at this snapshot. -/
theorem two_requests_insufficient (policy : QuotePolicy (Fin 3) 2) :
    ¬ policy.Guarantees (fun _ => 1 / 2000) (@Model.signal fixing0 fixing2) (@Model.price fixing0 fixing2) (1 / 1000) := by
  apply two_requests_fail center anchorModel _ low high _ _ policy
  · intro i
    rw [show anchorModel.signal i = (anchor.price (signalContract fixing0 fixing2 i).valueRat : ℝ)
      from modelOfTree_signal anchor anchor_accepted i, anchor_centers]
  · intro omitted
    fin_cases omitted
    · intro i hi
      exact ⟨modelOfTree_in_reply lo0 lo0_accepted center i (covered0 i hi).1,
        modelOfTree_in_reply hi0 hi0_accepted center i (covered0 i hi).2⟩
    · intro i hi
      exact ⟨modelOfTree_in_reply lo1 lo1_accepted center i (covered1 i hi).1,
        modelOfTree_in_reply hi1 hi1_accepted center i (covered1 i hi).2⟩
    · intro i hi
      exact ⟨modelOfTree_in_reply lo2 lo2_accepted center i (covered2 i hi).1,
        modelOfTree_in_reply hi2 hi2_accepted center i (covered2 i hi).2⟩
  · intro i
    fin_cases i
    · exact separated0
    · exact separated1
    · exact separated2

end DufetelleMath.Examples.ArchivedSPXPrimal.Information.{shard}.Replies"""


def generate(entry, shard, index):
    expected = {"group": "information", "rows": [index * 4, index * 4 + 2], "book": "autocall", "step": 2}
    if entry["case"] != expected:
        raise ValueError("unexpected common-reply case")
    if [a[0] for a in entry["answers"]] != list(SIGNALS) or any(
            Fraction(width) != Fraction(1, 2000) for _, _, width in entry["answers"]):
        raise ValueError("unexpected common box")
    if [b["omitted"] for b in entry["branches"]] != list(SIGNALS):
        raise ValueError("unexpected omitted-instrument schedule")
    anchor = [tuple(map(Fraction, path)) for path in entry["anchor"]]
    centers = vec(rat(value) for _, value, _ in entry["answers"])
    header = f"""import Examples.ArchivedSPXPrimal.{shard}
import Examples.ArchivedSPXReplies.Common

/-! Generated from the exact V13 common reply at {shard}. -/

namespace DufetelleMath.Examples.ArchivedSPXPrimal.Information.{shard}.Replies

open MathematicalFinance _root_.MeasureTheory
open DufetelleMath.Examples.ArchivedSPXPrimal.{shard}

local instance (n : ℕ) : MeasurableSpace (Fin n) := ⊤
local instance (n : ℕ) : MeasurableSingletonClass (Fin n) := ⟨fun _ => trivial⟩

def quotedMarket := market fixing0 fixing2

def center : Fin 3 → ℚ := {centers}"""
    accepted = f"""{SETTINGS}theorem anchor_centers : ∀ i : Fin 3,
    anchor.price (signalContract fixing0 fixing2 i).valueRat = center i := by
  decide +kernel"""
    branches = [branch_source(i, branch) for i, branch in enumerate(entry["branches"])]
    return "\n\n".join([header, certified_path("anchor", anchor), accepted, *branches, remainder(shard)]) + "\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path)
    parser.add_argument("--out", type=Path, default=Path("Examples/ArchivedSPXReplies"))
    args = parser.parse_args()
    with ZipFile(args.archive) as source:
        arch_read(source, "marches_v13.json", MARKETS_SHA)
        entries = arch_read(source, "arbre_v13.json", REPLIES_SHA)
    args.out.mkdir(parents=True, exist_ok=True)
    for i, (entry, shard) in enumerate(zip(entries, SHARDS, strict=True)):
        (args.out / f"{shard}.lean").write_text(generate(entry, shard, i))


if __name__ == "__main__":
    main()
