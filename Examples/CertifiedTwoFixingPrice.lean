import DufetelleMath.MathematicalFinance.RationalTwoTimeMarket
import DufetelleMath.MathematicalFinance.RationalPathTree
import Foundations.Optimization.AffineDomination
import DufetelleMath.MathematicalFinance.ZeroPutBoundary

/-!
# A two-fixing put/call certificate

A node at 1 branches to 0 and 2, each with mass 1/2. With the put
at strike 1 quoted exactly at 1/2, the call price is exactly 1/2.
The two signed multipliers are the finite put/call parity portfolios.
-/

namespace DufetelleMath.Examples.CertifiedTwoFixingPrice

open DufetelleMath.Optimization DufetelleMath.Probability
open DufetelleMath.MathematicalFinance MeasureTheory

private def market : RationalTwoTimeMarket (Fin 1) where
  payoff _ _ y := max (1 - y) 0
  quote _ := ⟨some (1 / 2), some (1 / 2)⟩

private def call : ℚ → ℚ → ℚ := fun _ y => max (y - 1) 0

private def tree : RationalTwoTimeLaw (Fin 1) (Fin 2) where
  initial _ := 1
  terminal j := if j = 0 then 0 else 2
  mass _ := 1 / 2

private def callCertificate (sign : ℚ) : UpperCertificate (Option (Fin 1 ⊕ Fin 1)) ℚ where
  multiplier i := if i.isSome then sign else 0
  rowCap i :=
    match i with
    | some (.inr _) => sign / 2
    | _ => 0
  residualBound := 0

theorem market_accepts : market.verify tree = true := by decide +kernel

theorem bounds_accept :
    market.verifyPriceBounds tree.initial tree.terminal call (1 / 2) (1 / 2)
      (callCertificate (-1)) (callCertificate 1) = true := by decide +kernel

/-- All market trees on the specified grid have the same call price. -/
theorem exact_price_on_grid {law : RationalTwoTimeLaw (Fin 1) (Fin 2)}
    (hfirst : law.initial = tree.initial) (hlast : law.terminal = tree.terminal)
    (h : market.verify law = true) :
    RationalTwoTimeMarket.price law call = 1 / 2 := by
  have hc : market.verifyPriceBounds law.initial law.terminal call (1 / 2) (1 / 2)
      (callCertificate (-1)) (callCertificate 1) = true := by
    rw [hfirst, hlast]
    exact bounds_accept
  exact le_antisymm (market.verifyPriceBounds_sound ((market.verify_eq_true _).mp h) call hc).2
    (market.verifyPriceBounds_sound ((market.verify_eq_true _).mp h) call hc).1

section Measure

local instance (n : ℕ) : MeasurableSpace (Fin n) := ⊤
local instance (n : ℕ) : MeasurableSingletonClass (Fin n) := ⟨fun _ => trivial⟩

/-- The accepted witness attains the claimed price under a genuine probability
measure for which the fixing process is a Mathlib martingale. -/
theorem martingale_price_attained :
    ∃ hLaw : IsRationalLaw tree.mass,
      Martingale tree.process RationalTwoTimeLaw.filtration hLaw.toMeasure ∧
      (∫ ω : Fin 1 × Fin 2, (call (tree.initial ω.1) (tree.terminal ω.2) : ℝ)
        ∂hLaw.toMeasure) = 1 / 2 := by
  have ha := (market.verify_eq_true tree).mp market_accepts
  refine ⟨ha.1.1, RationalTwoTimeLaw.martingale ha.1, ?_⟩
  rw [RationalTwoTimeMarket.integral_eq_price ha.1 call]
  norm_num [exact_price_on_grid rfl rfl market_accepts]

end Measure

example : ({ tree with mass := fun ω => if ω.2 = 0 then -1 / 2 else 3 / 2 } :
    RationalTwoTimeLaw (Fin 1) (Fin 2)).verify = false := by decide +kernel

example : ({ tree with mass := fun _ => 1 / 3 } :
    RationalTwoTimeLaw (Fin 1) (Fin 2)).verify = false := by decide +kernel

example : ({ tree with initial := fun _ => 0 } :
    RationalTwoTimeLaw (Fin 1) (Fin 2)).verify = false := by decide +kernel

example : ({ market with quote := fun _ => ⟨some (3 / 4), some 1⟩ } :
    RationalTwoTimeMarket (Fin 1)).verify tree = false := by decide +kernel

example : market.verifyPriceBounds tree.initial tree.terminal call (1 / 2) (1 / 3)
    (callCertificate (-1)) (callCertificate 1) = false := by decide +kernel

example : market.verifyPriceBounds tree.initial tree.terminal call (1 / 2) (1 / 2)
    (callCertificate 1) (callCertificate 1) = false := by decide +kernel

example : (Interval.mk (some (0 : ℚ)) none).support 1 = none := by decide +kernel
example : (Interval.mk none none : Interval ℚ).support 0 = some 0 := by decide +kernel

example : (AffineLine.mk (-1) 2 : AffineLine ℚ).verifyIcc 0 2 = true := by decide +kernel
example : (AffineLine.mk (-1) 2 : AffineLine ℚ).verifyIci 0 = false := by decide +kernel

example : (AffineLine.mk 1 (-1) : AffineLine ℚ).verifySeparable (AffineLine.mk 0 1)
    0 0 (-1) (some 2) none = true := by decide +kernel

example : (AffineLine.mk 1 (-1) : AffineLine ℚ).verifySeparable (AffineLine.mk 0 1)
    0 0 0 (some 2) none = false := by decide +kernel

private def pathPair : RationalPathTree Unit Bool :=
  ⟨fun _ => 1, fun _ => (), fun b => if b then 2 else 0, fun _ => 1 / 2⟩

private def reorderedPaths : RationalPathTree Unit Bool :=
  { pathPair with terminal := pathPair.terminal ∘ Bool.not }

private def narrowerPaths : RationalPathTree Unit Bool :=
  { pathPair with terminal := fun b => if b then 3 / 2 else 1 / 2 }

example : pathPair.verifyCommonMarginals reorderedPaths pathPair.terminal id Bool.not = true := by
  decide +kernel

example : narrowerPaths.verify = true := by decide +kernel

/-- Valid martingales of the same initial law may have different terminal laws. -/
example : pathPair.verifyCommonMarginals narrowerPaths
    (Sum.elim pathPair.terminal narrowerPaths.terminal) Sum.inl Sum.inr = false := by
  decide +kernel

end DufetelleMath.Examples.CertifiedTwoFixingPrice

/-! The physical witness from `faces_v13.json`, with its actual strict
threshold value at the strike. The submitted face-removal duals are separate. -/

namespace DufetelleMath.Examples.V13LockedMarket

open DufetelleMath.Probability DufetelleMath.MathematicalFinance MeasureTheory

private def tree : RationalTwoTimeLaw (Fin 1) (Fin 1) where
  initial _ := 1
  terminal _ := 1
  mass _ := 1

private def market : RationalTwoTimeMarket Bool where
  payoff first x y := max (1 - if first then x else y) 0
  quote _ := ⟨some 0, some 0⟩

private def digital : ℚ → ℚ → ℚ := fun _ y => if y < 1 then 1 else 0

theorem archived_atom_accepts : market.verify tree = true := by decide +kernel

theorem archived_atom_price : RationalTwoTimeMarket.price tree digital = 0 := by decide +kernel

end DufetelleMath.Examples.V13LockedMarket
