import DufetelleMath.MathematicalFinance.RationalPathTree
import Mathlib.Data.Fin.VecNotation

/-! Raw put bands and discounted contractual payoffs for the historical SPX panel. -/

namespace DufetelleMath.Examples.ArchivedSPXPrimal

open DufetelleMath.MathematicalFinance

structure PutQuote where
  strike : ℚ
  bid : ℚ
  ask : ℚ

structure Fixing where
  forward : ℚ
  discount : ℚ
  puts : Fin 11 → PutQuote

/-- All 22 retained puts, divided by the associated discounted forward. -/
def market (first last : Fixing) : RationalTwoTimeMarket (Fin 11 ⊕ Fin 11) where
  payoff
    | .inl i, x, _ => max ((first.puts i).strike / first.forward - x) 0
    | .inr i, _, y => max ((last.puts i).strike / last.forward - y) 0
  quote i :=
    let fixing := i.elim (fun _ => first) (fun _ => last)
    let put := i.elim first.puts last.puts
    let scale := fixing.discount * fixing.forward
    ⟨some (put.bid / scale), some (put.ask / scale)⟩

/-- The two books in the historical panel. -/
inductive Book where
  | autocall
  | memory

/-- The physical payoff at barrier equality uses the contractual inclusive inequality. -/
def payoff (book : Book) (first last : Fixing) (x y : ℚ) : ℚ :=
  let spot := first.forward * x
  let terminal := last.forward * y
  match book with
  | .autocall =>
    if 4400 ≤ spot then (26 / 25) * first.discount
    else if 3960 ≤ terminal then (27 / 25) * last.discount
    else last.discount * terminal / 4400
  | .memory =>
    if 4400 ≤ spot then (103 / 100) * first.discount
    else
      let earned : ℚ := if 4180 ≤ spot then 1 else 0
      let over : ℚ := if 4180 ≤ terminal then 1 else 0
      let loss := if 3960 ≤ terminal then 0 else last.discount * (1 - terminal / 4400)
      (3 / 100) * first.discount * earned +
        last.discount * (1 + (3 / 100) * (2 - earned) * over) - loss

end DufetelleMath.Examples.ArchivedSPXPrimal
