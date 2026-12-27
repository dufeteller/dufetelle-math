/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRScalarMarginalInverse
import Foundations.Analysis.WeightedScalarPriceFormNorm

/-! A common scalar form norm budget in every stationary price band. -/

open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal NNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 6250000
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

noncomputable local instance cirScalarPathNormGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirScalarPathNormGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]

local notation "μe" => cirEnergyMeasure ν rate j false
local notation "w" => volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight j)
local notation "V" => (cirClosedEnergyGraph ν rate μe : Type)
local notation "K" => cirConstantMarginalGraph hν hr j false
local notation "G" => (cirConstantMarginalGraph hν hr j false : Type)
local notation "H" => (Lp ℝ 2 w : Type)
local notation "B" => (Lp ℝ ⊤ w : Type)
local notation "Y" => (G →L[ℝ] ℝ)
local notation "τ" => volume.restrict (Ioc (0 : ℝ) T)
local notation "S" => (cirClosedEnergyMarginal hν hr j false).comp (K).subtypeL
local notation "D" => (cirClosedEnergyMarginalDerivative hν hr j false).comp (K).subtypeL

noncomputable local instance cirScalarPathNormFixedGroup : NormedAddCommGroup G :=
  (K).normedAddCommGroup

noncomputable local instance cirScalarPathNormFixedSpace : NormedSpace ℝ G :=
  (K).normedSpace

noncomputable local instance cirScalarPathNormFormGroup : NormedAddCommGroup (G →L[ℝ] Y) :=
  @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ _ _ inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance (RingHom.id ℝ) inferInstance

/-- The norm of the scalar price form path is bounded by the common
principal, mixed and reaction coefficient envelopes. -/
theorem norm_cirScalarMarginalSpatialPath_uniform_le
    (coeff : C(Icc (0 : ℝ) T,B × B × B × B)) {A B₀ Q₀ : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B₀) (hQ : 0 ≤ Q₀)
    (ha : ∀ t, ‖(coeff t).1‖ ≤ A)
    (hb : ∀ t, ‖(coeff t).2.1‖+‖(coeff t).2.2.1‖ ≤ B₀)
    (hq : ∀ t, ‖(coeff t).2.2.2‖ ≤ Q₀) :
    ‖cirScalarMarginalSpatialPath hν hr j coeff‖ ≤ A+B₀+Q₀ := by
  have hNonneg : 0 ≤ A+B₀+Q₀ := by positivity
  apply ((cirScalarMarginalSpatialPath hν hr j coeff).norm_le hNonneg).mpr
  intro t
  have hS (u : G) : ‖S u‖ ≤ ‖u‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [cirConstantMarginalGraph_light_norm_sq hν hr j u]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have hD (u : G) : ‖D u‖ ≤ ‖u‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [cirConstantMarginalGraph_light_norm_sq hν hr j u]
    exact le_add_of_nonneg_left (sq_nonneg _)
  have h := norm_weightedScalarPriceForm_le S D (coeff t).1 (coeff t).2.1
    (coeff t).2.2.1 (coeff t).2.2.2 hS hD
  have he : cirScalarMarginalSpatialPath hν hr j coeff t =
      weightedScalarPriceForm S D (coeff t).1 (coeff t).2.1 (coeff t).2.2.1 (coeff t).2.2.2 :=
    weightedScalarPriceCoefficientMap_apply S D _ _ _ _
  exact (congrArg norm he).le.trans (h.trans (by linarith only [ha t,hb t,hq t]))

end DufetelleMath.MathematicalFinance
