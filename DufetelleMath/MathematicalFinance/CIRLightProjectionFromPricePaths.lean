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

/-! The scalar physical diagonal inverse from continuous price coefficient paths. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

noncomputable local instance cirLightPriceProjectionGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirLightPriceProjectionGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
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

noncomputable local instance cirLightPriceProjectionScalarGroup : NormedAddCommGroup V₀ :=
  (K₀).normedAddCommGroup

noncomputable local instance cirLightPriceProjectionScalarSpace : NormedSpace ℝ V₀ :=
  (K₀).normedSpace

noncomputable local instance cirLightPriceProjectionScalarFormGroup : NormedAddCommGroup (V₀ →L[ℝ] Y₀) :=
  @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ _ _ inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance (RingHom.id ℝ) inferInstance

/-- The factor-marginal projection of the full equation is the actual
scalar evolution on the collected bounded price paths. -/
theorem cirFullLightEvolution_project_of_pricePaths (hT : 0 ≤ T) (a b c L q : C(Θ,B₀)) :
    let lift := cirLightBochnerPriceCoefficient hν hr j hT
    let A := cirFullLightEvolution hν hr ξ j (lift a) (lift b) (lift c) (lift L) (lift q)
    let r := cirLightMarginalSourceRestriction hν hr j
    let P₀ := zeroTraceTimeGraphMap (μ := τ) J J₀ 0 (cirConstantMarginalProjection hν hr j false)
      r (cirLightMarginalMass_projection hν hr j)
    (r.compLpL 2 τ).comp A =
      (cirScalarMarginalEvolution hν hr j hT (cirCollectedScalarPricePath j a b L q)).comp P₀ := by
  intro lift A r P₀
  let C := cirCollectedScalarPricePath j a b L q
  let A₀ := boundedBochnerTimePath hT (cirScalarMarginalSpatialPath hν hr j C)
  let tProj := projIcc 0 T hT
  have hA₀ : A₀ =ᵐ[τ] fun t => weightedScalarPriceForm S₀ D₀ ((1/2 : ℝ) • a (tProj t)) (b (tProj t))
      (bochnerScalarMul (L (tProj t)) ((1/2 : ℝ) • a (tProj t)))
      (bochnerScalarMul (L (tProj t)) (b (tProj t))+q (tProj t)) := by
    filter_upwards [boundedBochnerTimePath_ae hT (cirScalarMarginalSpatialPath hν hr j C)] with t ht
    exact ht.trans (weightedScalarPriceCoefficientMap_apply S₀ D₀ _ _ _ _)
  change (r.compLpL 2 τ).comp A = (zeroTraceEvolutionOfClass J₀ A₀).comp P₀
  exact cirFullLightEvolution_marginal hν hr ξ j (lift a) (lift b) (lift c) (lift L) (lift q)
    (a ∘ tProj) (b ∘ tProj) (c ∘ tProj) (L ∘ tProj) (q ∘ tProj)
    (cirLightBochnerPriceCoefficient_ae hν hr j hT a) (cirLightBochnerPriceCoefficient_ae hν hr j hT b)
    (cirLightBochnerPriceCoefficient_ae hν hr j hT c) (cirLightBochnerPriceCoefficient_ae hν hr j hT L)
    (cirLightBochnerPriceCoefficient_ae hν hr j hT q) A₀ hA₀

end DufetelleMath.MathematicalFinance
