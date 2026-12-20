import DufetelleMath.MathematicalFinance.CIRPhysicalJetLinearMaps
import DufetelleMath.MathematicalFinance.CIRPairedEnergyJetOperator

/-! Uniqueness for both graph resolutions and the assembled physical states. -/

open MeasureTheory Set
open scoped ENNReal ContDiff

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 240000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

attribute [local instance] cirUniformRankedHeavyGraphGroup cirUniformRankedHeavyGraphSpace

variable {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) {T : ℝ}
  [lo : ∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) false)]
  [hi : ∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) true)]

variable {P : ∀ j : ℤ, CIRPhysicalJetEquation ν rate (j : ℝ) T}
    {B₀ B₁ C₀ C₁ : ℝ} (R : ∀ j, CIRPhysicalJetResolution hν hr (P j) B₀ B₁)
    (Q : ∀ j, CIRPhysicalJetResolution hν hr (P j) C₀ C₁)

local notation "K" => cirJetFluxFamily (T := T) hν hr true

/-- Different choices of diagonal equivalences and bounds give the same graph solution. -/
theorem cirPhysicalJetResolution_solve_eq (f : K) (j : ℤ) :
    (R j).solve (cirJetFluxAt hν hr true f j) = (Q j).solve (cirJetFluxAt hν hr true f j) := by
  let g := cirJetFluxAt hν hr true f j
  have e := cirPhysicalJet_injective (R j).invLight
    (((R j).light _ g rfl).trans ((Q j).light _ g rfl).symm)
  exact Prod.ext e (cirPhysicalJet_injective (R j).invHeavy
    (((R j).heavy g).trans ((congrArg ((P j).ranked g) e).trans ((Q j).heavy g).symm)))

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

local notation "L[" R "," f "]" => cirJetSolvedLight (X := X) hν hr (P := P) R f
local notation "H[" R "," f "]" => cirJetSolvedHeavy (X := X) hν hr (P := P) R f

/-- Uniqueness in the physical space, including every weak price coordinate and trace. -/
theorem cirJetLinearSolution_apply_eq (hT : 0 ≤ T) (n : ℕ) (f : X → K)
    {B C : ℝ} {S S' : cirJetLinearOperator hν hr hT n X}
    (hs : IsCIRJetLinearSolution hν hr hT n L[R,f] H[R,f] B S)
    (hs' : IsCIRJetLinearSolution hν hr hT n L[Q,f] H[Q,f] C S') (x : X) :
    cirJetLinearOperatorApply hν hr hT n S x = cirJetLinearOperatorApply hν hr hT n S' x := by
  have e (j : ℤ) := cirPhysicalJetResolution_solve_eq hν hr (P := P) R Q (f x) j
  have e₀ (j : ℤ) : L[R,f] j x = L[Q,f] j x := congrArg Prod.fst (e j)
  have e₁ (j : ℤ) : H[R,f] j x = H[Q,f] j x := congrArg Prod.snd (e j)
  refine cirTwoWeightTimeEnergyPriceSpace_ext hν hr hT n ?_ ?_
  · intro i j
    refine ((hs.2 x).1 i j).trans (Eq.trans ?_ ((hs'.2 x).1 i j).symm)
    exact congrArg (fun z => cirJetTrace (ν := ν) (rate := rate) hT false j
      (iteratedDeriv i.1 (cirJetOrbit hν hr false j z) 0)) (e₀ j)
  · intro i j
    refine ((hs.2 x).2 i j).trans (Eq.trans ?_ ((hs'.2 x).2 i j).symm)
    exact congrArg (fun z => cirJetTrace (ν := ν) (rate := rate) hT true j
      (iteratedDeriv i.1 (cirJetOrbit hν hr true j z) 0)) (e₁ j)

end DufetelleMath.MathematicalFinance
