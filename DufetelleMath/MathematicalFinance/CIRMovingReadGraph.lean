/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingReadSlope
import DufetelleMath.MathematicalFinance.CIRMovingReadUntilt
import DufetelleMath.MathematicalFinance.CIRMovingGammaPath

/-! The continuous moving read determines both scalar Bochner coordinates on the physical graph. -/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
namespace DufetelleMath.MathematicalFinance
open DufetelleMath.Analysis

open ProbabilityTheory
set_option backward.isDefEq.respectTransparency false
attribute [local instance] cirUniformMomentJetGroup cirUniformMomentJetSpace
variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate)
  (hT : 0 ≤ T) (s : ℕ) (j : ℤ)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j:ℝ) false)]
local notation "γ" => gammaMeasure ν rate
local notation "τ" => volume.restrict (Ioc (0:ℝ) T)
local notation "Θ" => Icc (0:ℝ) T
local notation "μe" => cirEnergyMeasure ν rate (j:ℝ) false
local notation "V" => (cirClosedEnergyGraph ν rate μe : Type)
local notation "S" => cirClosedEnergyGraph_component ν rate μe 0
local notation "G" => (timeContinuousImageGraph hT S : Type)
local notation "H" => (Lp ℝ 2 (volume.withDensity (ENNReal.ofReal ∘ cirScalarPriceWeight j)) : Type)
local notation "Y" => cirScalarBochnerJetDomain hT s
local notation "B[" z "]" => cirScalarBochnerJet hT s z j
local notation "A[" h "," i "]" => cirClosedEnergyFactorMoment hν hr (j:ℝ) false h i
local notation "Pair" => cirVariableGammaPivotPairing hν hr (j:ℝ) false
local notation "hp" => (cirRelativeMarginalScalarMomentProfiles hν hr).1
local notation "hk" => (cirRelativeFactorScalarMomentProfiles hν hr).1
local notation "π₀" => clampTimeInterval hT

variable {δ : ℝ} (α : C(Icc (0:ℝ) T,ℝ)) (hd : 0 < δ) (ha : ∀ t, δ ≤ α t)
local notation "p[" h "]" => cirMovingGammaPath α hd ha h
local notation "D[" t "]" => cirEnergyGraph_inverseTilt hν hr (j:ℝ) false (α (π₀ t))
  (hd.le.trans (ha (π₀ t)))
local notation "Q" => cirConstantMarginalProjection hν hr (j:ℝ) false
local notation "K" => cirClosedEnergyFactorMoment hν hr (j:ℝ) false (cirGammaFactorMoment_memLp hν hr).1 0
local notation "Kx" => cirClosedEnergyFactorMoment hν hr (j:ℝ) false (cirGammaFactorMoment_memLp hν hr).2 1

def HasCIRMovingReadSlope {ψ ψx : ℝ → ℝ} (hψ : MemLp ψ 2 γ) (hψx : MemLp ψx 2 γ) : Prop :=
  ∀ (u : G) (z : Y)
    (_hz : ∀ t : Θ, ((z.val j).val.1 t).val 0 = Pair (p[hψ] t) (u.val.1 t)),
    ∀ᵐ t ∂τ, B[z] 0 t = A[hψ,0] (D[t] (u.val.2 t)) ∧
      B[z] 1 t = A[hψx,1] (D[t] (u.val.2 t))

theorem cirMovingRead_bochner
    {ψ ψx : ℝ → ℝ} (hψS : ContDiff ℝ ∞ ψ) (hψ : MemLp ψ 2 γ) (hψx : MemLp ψx 2 γ)
    (hMatch : ∀ᵐ y ∂γ, ψx y * Real.sqrt (rate*y/ν) = ψ y) :
    HasCIRMovingReadSlope hν hr hT s j α hd ha hψ hψx := by
  intro u z hz
  refine cirScalarBochnerJet_of_physicalMoment hν hr hT s j hψS hψ hψx hMatch
    (fun t => D[t] (u.val.2 t)) z ?_
  have h := (mem_timeContinuousImageGraph_iff hT S u.val.1 u.val.2).mp u.property
  filter_upwards [h] with t ht
  rw [hz,ht]
  exact cirMovingRead_inverseTilt hν hr (j:ℝ) false (α (π₀ t))
    (hd.le.trans (ha (π₀ t))) hψ (u.val.2 t)

end DufetelleMath.MathematicalFinance
