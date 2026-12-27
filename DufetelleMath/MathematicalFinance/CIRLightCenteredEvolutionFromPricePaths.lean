/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRLightCenteredPricePathInverse

/-! The actual lifted centered Bochner class has an inverse under Gårding hypotheses. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 150000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

noncomputable local instance cirLightCenteredEvolutionPathGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirLightCenteredEvolutionPathGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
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

noncomputable local instance cirLightCenteredEvolutionPathScalarGroup : NormedAddCommGroup V₀ :=
  (K₀).normedAddCommGroup

noncomputable local instance cirLightCenteredEvolutionPathScalarSpace : NormedSpace ℝ V₀ :=
  (K₀).normedSpace

noncomputable local instance cirLightCenteredEvolutionPathScalarFormGroup : NormedAddCommGroup (V₀ →L[ℝ] Y₀) :=
  @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ _ _ inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance (RingHom.id ℝ) inferInstance

private theorem boundedBochnerTimePath_zero_lifted (hT : 0 ≤ T) :
    boundedBochnerTimePath hT (0 : C(Θ,B)) = 0 := by
  apply Lp.ext
  filter_upwards [boundedBochnerTimePath_ae hT (0 : C(Θ,B)), Lp.coeFn_zero B ⊤ τ] with _ ht ht'
  exact ht.trans ht'.symm

/-- The actual centered block of the full physical light equation has the
Gårding inverse, including the literal zero Bochner vertical coefficient. -/
theorem isInvertible_cirLightCenteredEvolution_of_pricePaths (hT : 0 ≤ T) (a b c L q : C(Θ,B₀))
    {κ β : ℝ} (hκ : 0 < κ) (hβ : 0 ≤ β) :
    let P := cirLightPriceCoefficientPath hν hr j
    let lift := cirLightBochnerPriceCoefficient hν hr j hT
    let A₁ := cirCenteredTranslatedBochnerForm hν hr ξ j false (lift a) (lift b) (lift c) (lift L) 0 (lift q) 0
    (∀ t (u : V), cirClosedEnergyMarginal hν hr j false u = 0 →
      κ*‖u‖^2 ≤ cirLinearizedSpatialForm hν hr ξ j false (P a t) (P b t) (P c t) (P L t) 0 (P q t) u u+
        β*‖S u‖^2) → (zeroTraceEvolutionOfClass J₁ A₁).IsInvertible := by
  intro P lift A₁ hG
  let σ := boundedBochnerTimePath hT (0 : C(Θ,B))
  let form (s : W) := cirCenteredTranslatedBochnerForm hν hr ξ j false (lift a) (lift b) (lift c) (lift L) s (lift q) 0
  let op (s : W) : zeroTraceTimeGraph (μ := τ) J₁ 0 →L[ℝ] Lp Y₁ 2 τ := zeroTraceEvolutionOfClass J₁ (form s)
  have hσ : σ = 0 := boundedBochnerTimePath_zero_lifted (ν := ν) (rate := rate) j hT
  have hA : (op σ).IsInvertible :=
    isInvertible_cirLightCenteredPricePath hν hr ξ j hT a b c L q hκ hβ hG
  change (op 0).IsInvertible
  exact Eq.mp (congrArg (fun s : W => (op s).IsInvertible) hσ) hA

end DufetelleMath.MathematicalFinance
