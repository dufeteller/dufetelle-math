/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRLightInverseFromPricePathBlocks
import DufetelleMath.MathematicalFinance.CIRLightCenteredEvolutionFromPricePaths
import DufetelleMath.MathematicalFinance.CIRCollectedScalarEvolutionInverse

/-! Physical Gårding hypotheses for the complete light CIR inverse. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

noncomputable local instance cirPhysicalLightGardingInverseGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirPhysicalLightGardingInverseGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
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

noncomputable local instance cirPhysicalLightGardingInverseScalarGroup : NormedAddCommGroup V₀ :=
  (K₀).normedAddCommGroup

noncomputable local instance cirPhysicalLightGardingInverseScalarSpace : NormedSpace ℝ V₀ :=
  (K₀).normedSpace

noncomputable local instance cirPhysicalLightGardingInverseScalarFormGroup : NormedAddCommGroup (V₀ →L[ℝ] Y₀) :=
  @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ _ _ inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance (RingHom.id ℝ) inferInstance

/-- Ellipticity of the scalar price field and the centered physical Gårding
estimate give an inverse for the complete light equation. -/
theorem isInvertible_cirFullLightEvolution_of_priceEnvelope (hT : 0 ≤ T) (a b c L q : C(Θ,B₀))
    {aMin aMax bMax LMax qMax κ β : ℝ} (haMin : 0 < aMin) (haMax : 0 ≤ aMax) (hbMax : 0 ≤ bMax)
    (hLMax : 0 ≤ LMax) (hqMax : 0 ≤ qMax)
    (ha : ∀ t, ∀ᵐ x ∂w, aMin ≤ a t x) (hA : ∀ t, ‖a t‖ ≤ aMax)
    (hB : ∀ t, ‖b t‖ ≤ bMax) (hL : ∀ t, ‖L t‖ ≤ LMax) (hQ : ∀ t, ‖q t‖ ≤ qMax)
    (hκ : 0 < κ) (hβ : 0 ≤ β)
    (hG : ∀ t (u : V), cirClosedEnergyMarginal hν hr j false u = 0 →
      let lift := cirLightPriceCoefficientLift hν hr j
      κ*‖u‖^2 ≤ cirLinearizedSpatialForm hν hr ξ j false (lift (a t)) (lift (b t))
        (lift (c t)) (lift (L t)) 0 (lift (q t)) u u+β*‖S u‖^2) :
    let lift := cirLightBochnerPriceCoefficient hν hr j hT
    (cirFullLightEvolution hν hr ξ j (lift a) (lift b) (lift c) (lift L) (lift q)).IsInvertible := by
  intro lift
  have h₀ : (cirScalarMarginalEvolution hν hr j hT (cirCollectedScalarPricePath j a b L q)).IsInvertible :=
    isInvertible_cirCollectedScalarEvolution_of_priceEnvelope hν hr j hT a b L q haMin haMax hbMax hLMax hqMax ha hA hB hL hQ
  let A₁ := cirCenteredTranslatedBochnerForm hν hr ξ j false (lift a) (lift b) (lift c) (lift L) 0 (lift q) 0
  have h₁ : (zeroTraceEvolutionOfClass J₁ A₁).IsInvertible :=
    isInvertible_cirLightCenteredEvolution_of_pricePaths hν hr ξ j hT a b c L q hκ hβ hG
  exact isInvertible_cirFullLightEvolution_of_pricePathBlocks hν hr ξ j hT a b c L q h₀ h₁

end DufetelleMath.MathematicalFinance
