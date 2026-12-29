/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingFlowStep

/-! Positive conservative evolution and physical generator on every initial interval. -/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
namespace DufetelleMath.MathematicalFinance
open DufetelleMath.Analysis

open InnerProductSpace
set_option backward.isDefEq.respectTransparency false
attribute [local instance] cirMovingPrincipalFormGraphGroup cirMovingPrincipalFormGraphSpace
variable {ν rate a₀ a₁ r B ξ T ε : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℤ)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j:ℝ) false)]
  (s : Icc (0:ℝ) T → CIRMovingSurfaceAt a₀ a₁ r)
  (d : Icc (0:ℝ) T → CIRMovingDriftAt B) (hT : 0 ≤ T)
  (hT' : T ≤ cirMovingCommonDuration hν hr a₀ a₁ r B ξ)
  (m : Icc (0:ℝ) T → CIRMovingIncrementAt ε)
local notation "Θ" => Icc (0:ℝ) T
local notation "μe" => cirEnergyMeasure ν rate (j:ℝ) false
local notation "V" => (cirClosedEnergyGraph ν rate μe : Type)
local notation "Y" => (V →L[ℝ] ℝ)
local notation "H" => (Lp ℝ 2 μe : Type)
local notation "S" => cirClosedEnergyGraph_component ν rate μe 0
local notation "X" => cirClosedEnergyGraph_component ν rate μe 1
local notation "R" => cirMovingPrincipalRadius hν hr a₀ a₁ r
local notation "L" => cirMovingCommonSpeed hν hr a₀ a₁ r B ξ
local notation "κ" => cirMovingPrincipalCoercivity ν rate a₀ r ξ
local notation "β" => cirMovingCommonMass hν hr a₀ a₁ r B ξ
local notation "α[" t "]" => R-L*((t):ℝ)
local notation "I[" t "]" => cirMovingCurrentIncrement hν hr j false (s t) ξ (d t) (α[t]) (m t)
local notation "A[" t "]" => cirMovingFrozenForm hν hr j false (s t) ξ (d t) (α[t]) (m t)
local notation "U[" t "]" => cirMovingPriceCorrection hν hr (j:ℝ) false (d t)
local notation "cl" => clampTimeInterval hT
local notation "Form" => (fun t : ℝ => A[cl t])
local notation "Op" => (H →L[ℝ] H)
local notation "D" => cirMovingTestPath hν hr j s hT'
local notation "P" => cirMovingTailPotential hν hr (j:ℝ) false
local notation "Pot" => ((L/2) • P)
local notation "pr" => projIcc 0 T hT
local notation "Delta[" t "," u "]" => ((-A[t] u + Pot u).comp (D t))
local notation "ha[" t "]" => (cirMovingCommonTilt_range (ξ:=ξ) (B:=B) hν hr (s t)
  (t).2.1 ((t).2.2.trans hT')).1.le
local notation "Q[" b "," t "]" => cirMovingWeightedLaw ν rate b (α[t])
local notation "At[" t "]" => (fun x => (s t).a x * (1+(m t).p x))
local notation "Ct[" t "]" => (fun x => (d t).c x * (1+(m t).q x))
local notation "Gen[" b "," t "]" => IsCIRMovingBandGenerator hν hr (j:ℝ) ξ
  At[t] Ct[t] (cirStationaryMassPriceProfile b)
local notation "Inv[" t "]" => cirPivotInverseTilt hν (rate:=rate) (j:ℝ) false (α[t]) ha[t]

/-- Restrict the full-line evolution to the pricing interval with the
finite physical references at its two endpoints. -/
theorem cirMovingFrozenFlow_pricing {b : ℝ} (hj : (j:ℝ) = 0) (hb : 1 ≤ b)
    (hξ : 0 < ξ) (ht : IsCIRMovingTolerance hν hr a₀ a₁ r B ξ ε)
    (hg : HasCIRMovingFlowGenerator hν hr j s d hT' m b)
    {F : ℝ → ℝ → Op} (h : IsPivotFormFlow S Form F) :
    IsCIRMovingPricingEvolution hT ν rate ξ (fun t => At[cl t]) (fun t => Ct[cl t])
      (fun t : Θ => Q[b,t]) (fun i k : Θ => F i k) := by
  have hp := cirMovingFrozenFlow_nonnegative hν hr j s d hT hT' m hξ ht h
  refine ⟨fun i k hik => hp i k hik,fun i => IsPivotFormFlow.diagonal S Form h i,
    fun i k l hik hkl => IsPivotFormFlow.compose S Form h hik hkl,
    cirMovingFrozenFlow_mass hν hr j s d hT hT' m hj hb hg h,?_⟩
  intro i k hik v hv
  exact cirMovingFrozenFlow_step hν hr j s d hT hT' m hj hb hg h i k hik v hv
    (fun t hit => hp i t hit v hv)

end DufetelleMath.MathematicalFinance
