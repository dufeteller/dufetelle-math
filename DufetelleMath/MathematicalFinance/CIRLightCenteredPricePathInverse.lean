/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRLightEvolutionDiagonal
import DufetelleMath.MathematicalFinance.CIRLightPriceCoefficientLift
import DufetelleMath.MathematicalFinance.CIRCenteredClassIsInvertible

/-! The centered physical diagonal inverse from continuous price coefficient paths. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 150000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

noncomputable local instance cirCenteredPricePathInverseGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirCenteredPricePathInverseGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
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

noncomputable local instance cirCenteredPricePathInverseScalarGroup : NormedAddCommGroup V₀ :=
  (K₀).normedAddCommGroup

noncomputable local instance cirCenteredPricePathInverseScalarSpace : NormedSpace ℝ V₀ :=
  (K₀).normedSpace

noncomputable local instance cirCenteredPricePathInverseScalarFormGroup : NormedAddCommGroup (V₀ →L[ℝ] Y₀) :=
  @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ _ _ inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance (RingHom.id ℝ) inferInstance

/-- The factor-constant lift of an entire continuous price path. -/
noncomputable def cirLightPriceCoefficientPath (a : C(Θ,B₀)) : C(Θ,B) :=
  ⟨fun t => cirLightPriceCoefficientLift hν hr j (a t),
    (cirLightPriceCoefficientLift hν hr j).continuous.comp a.continuous⟩

/-- The centered inverse on the factor-constant continuous paths, with the
vanishing vertical coefficient represented as a constant compact path. -/
theorem isInvertible_cirLightCenteredPricePath (hT : 0 ≤ T) (a b c L q : C(Θ,B₀))
    {κ β : ℝ} (hκ : 0 < κ) (hβ : 0 ≤ β) :
    let P := cirLightPriceCoefficientPath hν hr j
    let bσ := (0 : C(Θ,B))
    let bb := boundedBochnerTimePath hT
    let A₁ := cirCenteredTranslatedBochnerForm hν hr ξ j false (bb (P a)) (bb (P b))
      (bb (P c)) (bb (P L)) (bb bσ) (bb (P q)) 0
    (∀ t (u : V), cirClosedEnergyMarginal hν hr j false u = 0 →
      κ*‖u‖^2 ≤ cirLinearizedSpatialForm hν hr ξ j false (P a t) (P b t) (P c t) (P L t) (bσ t) (P q t) u u+
        β*‖S u‖^2) → (zeroTraceEvolutionOfClass J₁ A₁).IsInvertible := by
  intro P bσ bb A₁ hG
  exact isInvertible_cirCenteredClass_of_garding hν hr ξ j false hT (P a) (P b) (P c) (P L) bσ (P q) hκ hβ hG

end DufetelleMath.MathematicalFinance
