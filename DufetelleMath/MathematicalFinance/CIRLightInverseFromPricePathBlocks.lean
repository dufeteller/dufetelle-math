/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRLightEvolutionFromDiagonals
import DufetelleMath.MathematicalFinance.CIRLightProjectionFromPricePaths
import DufetelleMath.MathematicalFinance.CIRLightSectionFromPricePaths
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

noncomputable local instance cirPhysicalLightBlockInverseGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirPhysicalLightBlockInverseGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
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

noncomputable local instance cirPhysicalLightBlockInverseScalarGroup : NormedAddCommGroup V₀ :=
  (K₀).normedAddCommGroup

noncomputable local instance cirPhysicalLightBlockInverseScalarSpace : NormedSpace ℝ V₀ :=
  (K₀).normedSpace

noncomputable local instance cirPhysicalLightBlockInverseScalarFormGroup : NormedAddCommGroup (V₀ →L[ℝ] Y₀) :=
  @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ _ _ inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance (RingHom.id ℝ) inferInstance

/-- The actual full light inverse follows from the inverses of the scalar
price equation and the centered equation on the lifted coefficient path. -/
theorem isInvertible_cirFullLightEvolution_of_pricePathBlocks (hT : 0 ≤ T) (a b c L q : C(Θ,B₀)) :
    let lift := cirLightBochnerPriceCoefficient hν hr j hT
    let A₀ := cirScalarMarginalEvolution hν hr j hT (cirCollectedScalarPricePath j a b L q)
    let A₁ := cirCenteredTranslatedBochnerForm hν hr ξ j false (lift a) (lift b) (lift c) (lift L) 0 (lift q) 0
    A₀.IsInvertible → (zeroTraceEvolutionOfClass J₁ A₁).IsInvertible →
      (cirFullLightEvolution hν hr ξ j (lift a) (lift b) (lift c) (lift L) (lift q)).IsInvertible := by
  intro lift A₀ A₁ h₀ h₁
  obtain ⟨E₀,e₀⟩ := h₀
  obtain ⟨E₁,e₁⟩ := h₁
  let r := cirLightMarginalSourceRestriction hν hr j
  let P₀ := zeroTraceTimeGraphMap (μ := τ) J J₀ 0 (cirConstantMarginalProjection hν hr j false)
    r (cirLightMarginalMass_projection hν hr j)
  let L₁ := (cirLightCenteredSourceLift hν hr j).compLpL 2 τ
  let A := cirFullLightEvolution hν hr ξ j (lift a) (lift b) (lift c) (lift L) (lift q)
  let I₁ := cirLightCenteredEvolutionGraphLift (T := T) hν hr j
  have p₀ : (r.compLpL 2 τ).comp A = A₀.comp P₀ :=
    cirFullLightEvolution_project_of_pricePaths hν hr ξ j hT a b c L q
  have p₁ : A.comp I₁ = L₁.comp (zeroTraceEvolutionOfClass J₁ A₁) :=
    cirFullLightEvolution_section_of_pricePaths hν hr ξ j hT a b c L q
  exact isInvertible_cirLightFullEvolution_of_diagonals hν hr j A E₀ E₁
    (p₀.trans (congrArg (fun e => e.comp P₀) e₀.symm))
    (p₁.trans (congrArg (fun e => L₁.comp e) e₁.symm))

end DufetelleMath.MathematicalFinance
