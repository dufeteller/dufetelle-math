/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRLightEvolutionDiagonal
import DufetelleMath.MathematicalFinance.CIRLightPriceCoefficientLift
import DufetelleMath.MathematicalFinance.CIRCenteredClassInverse

/-! The centered physical diagonal inverse from continuous price coefficient paths. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

noncomputable local instance cirLightPriceSectionGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirLightPriceSectionGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (ξ j : ℝ)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]

local notation "μe" => cirEnergyMeasure ν rate j false
local notation "w" => volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight j)
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "Θ" => Icc (0 : ℝ) T
local notation "V" => (cirClosedEnergyGraph ν rate μe : Type)
local notation "K₀" => cirConstantMarginalGraph hν hr j false
local notation "K₁" => cirCenteredGraphSubmodule hν hr j false
local notation "V₀" => (K₀ : Type)
local notation "V₁" => (K₁ : Type)
local notation "H" => (Lp ℝ 2 μe : Type)
local notation "S" => cirClosedEnergyGraph_component ν rate μe 0
local notation "J" => hilbertPivotMass S
local notation "J₀" => cirScalarMarginalMass hν hr j
local notation "J₁" => cirCenteredGraphMass hν hr j false
local notation "G" => (zeroTraceTimeGraph (μ := τ) J 0 : Type)
local notation "Y" => (V →L[ℝ] ℝ)
local notation "Y₀" => (V₀ →L[ℝ] ℝ)
local notation "Y₁" => (V₁ →L[ℝ] ℝ)
local notation "B₀" => (Lp ℝ ⊤ w : Type)
local notation "B" => (Lp ℝ ⊤ μe : Type)
local notation "W" => (Lp B ⊤ τ : Type)
local notation "S₀" => (cirClosedEnergyMarginal hν hr j false).comp (K₀).subtypeL
local notation "D₀" => (cirClosedEnergyMarginalDerivative hν hr j false).comp (K₀).subtypeL

noncomputable local instance cirLightPriceSectionScalarGroup : NormedAddCommGroup V₀ :=
  (K₀).normedAddCommGroup

noncomputable local instance cirLightPriceSectionScalarSpace : NormedSpace ℝ V₀ :=
  (K₀).normedSpace

noncomputable local instance cirLightPriceSectionScalarFormGroup : NormedAddCommGroup (V₀ →L[ℝ] Y₀) :=
  @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ _ _ inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance (RingHom.id ℝ) inferInstance

/-- The factor-centered section of the full equation is the actual
centered physical evolution on the lifted coefficient path. -/
theorem cirFullLightEvolution_section_of_pricePaths (hT : 0 ≤ T) (a b c L q : C(Θ,B₀)) :
    let lift := cirLightBochnerPriceCoefficient hν hr j hT
    let A := cirFullLightEvolution hν hr ξ j (lift a) (lift b) (lift c) (lift L) (lift q)
    let I₁ := cirLightCenteredEvolutionGraphLift (T := T) hν hr j
    let L₁ := (cirLightCenteredSourceLift hν hr j).compLpL 2 τ
    let A₁ := cirCenteredTranslatedBochnerForm hν hr ξ j false (lift a) (lift b) (lift c) (lift L) 0 (lift q) 0
    A.comp I₁ = L₁.comp (zeroTraceEvolutionOfClass J₁ A₁) := by
  intro lift A I₁ L₁ A₁
  let tProj := projIcc 0 T hT
  exact cirFullLightEvolution_centered hν hr ξ j (lift a) (lift b) (lift c) (lift L) (lift q)
    (fun t x => a (tProj t) x) (fun t x => b (tProj t) x) (fun t x => c (tProj t) x)
    (fun t x => L (tProj t) x) (fun t x => q (tProj t) x)
    (cirLightBochnerPriceCoefficient_ae hν hr j hT a) (cirLightBochnerPriceCoefficient_ae hν hr j hT b)
    (cirLightBochnerPriceCoefficient_ae hν hr j hT c) (cirLightBochnerPriceCoefficient_ae hν hr j hT L)
    (cirLightBochnerPriceCoefficient_ae hν hr j hT q)

end DufetelleMath.MathematicalFinance
