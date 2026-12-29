/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingJetResolution

/-! A choice of the equations for all starting intervals of the
market, with one pair of bounds. -/
open MeasureTheory Set TopologicalSpace
open scoped ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance
open DufetelleMath.Analysis

variable {ν rate a₀ a₁ r B T ξ : ℝ} (hν : 1 < ν) (hr : 0 < rate)
  [∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i:ℝ) false)]
  [∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i:ℝ) true)]
  (s : Icc (0:ℝ) T → CIRMovingSurfaceAt a₀ a₁ r)
  (d : ℤ → Icc (0:ℝ) T → CIRMovingDriftAt B) (hT : 0 ≤ T)
  (hT' : T ≤ cirMovingCommonDuration hν hr a₀ a₁ r B ξ)
local notation "Θ" => Icc (0:ℝ) T
local notation "U" => BoundedContinuousFunction ℝ ℝ
local notation "K₀" => cirMovingFullLightBudget hν hr a₀ a₁ r B ξ
local notation "K₁" => cirMovingHeavyInverseBudget hν hr a₀ a₁ r B ξ

def cirMovingInitialInclusion (t : Θ) : Icc (0:ℝ) t.val → Θ :=
  fun x => ⟨x.1,x.2.1,x.2.2.trans t.2.2⟩

local notation "i[" t "]" => cirMovingInitialInclusion t
local notation "Sys[" t "," j "]" => CIRPhysicalJetEquation ν rate (j:ℝ) (t).val

def IsCIRMovingJetFamily (P : ∀ t : Θ, ∀ j : ℤ, Sys[t,j]) : Prop :=
  ∀ t j, IsCIRMovingJetEquation hν hr j (s ∘ i[t]) (d j ∘ i[t]) t.2.1 (t.2.2.trans hT') (P t j)

def HasCIRMovingJetFamily : Prop :=
  ∃ P : ∀ t : Θ, ∀ j : ℤ, Sys[t,j], IsCIRMovingJetFamily hν hr s d hT' P ∧
    ∀ t j, Nonempty (CIRPhysicalJetResolution hν hr (P t j) |K₀| |K₁|)

include hT in
theorem exists_cirMovingJetFamily (hξ : 0 < ξ)
    (h : ∀ j, HasCIRMovingPricePath s (d j))
    (hc : ∀ j, HasCIRMovingCovariance s (d j) ν rate ξ)
    (a D : C(Θ,U)) (ha : ∀ t x, a t x = (s t).a x) (hD : ∀ j t x, D t x = (d j t).D x) :
    HasCIRMovingJetFamily hν hr s d hT' := by
  let p (j : ℤ) := Classical.choice
    (exists_cirMovingScalarData j s (d j) hT (h j) a D ha (hD j))
  have sol (t : Θ) (j : ℤ) : HasCIRMovingJetResolution hν hr j
      (s ∘ i[t]) (d j ∘ i[t]) t.2.1 (t.2.2.trans hT') := by
    have hi : Continuous i[t] := continuous_subtype_val.subtype_mk _
    have g : HasCIRMovingPricePath (s ∘ i[t]) (d j ∘ i[t]) :=
      ⟨fun x => ((h j).variance x).comp hi, fun x => ((h j).correlation x).comp hi,
        fun x => ((h j).drift x).comp hi, fun x => ((h j).transport x).comp hi,
        fun x y => (h j).score (i[t] x) (i[t] y)⟩
    exact exists_cirMovingJetResolution hν hr j _ _ t.2.1 (t.2.2.trans hT')
      (CIRMovingScalarData.restrict j s (d j) (p j) t.2.2) hξ g (fun z => hc j (i[t] z))
  exact ⟨fun t j => Classical.choose (sol t j),fun t j => (Classical.choose_spec (sol t j)).1,
    fun t j => (Classical.choose_spec (sol t j)).2⟩

end DufetelleMath.MathematicalFinance
