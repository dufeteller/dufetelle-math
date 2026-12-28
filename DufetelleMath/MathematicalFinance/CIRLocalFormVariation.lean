/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRLocalCovarianceFactor
import DufetelleMath.MathematicalFinance.CIRSpatialCoefficientPerturbation

/-! The coefficient dependence of a local form with fixed scores. -/

open TopologicalSpace Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Interval

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

noncomputable local instance cirFormVariationGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirFormVariationGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

variable {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) (ξ j : ℝ) (heavy : Bool)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]

local notation "μe" => cirEnergyMeasure ν rate j heavy
local notation "V" => (cirClosedEnergyGraph ν rate μe : Type)
local notation "H" => (Lp ℝ 2 μe : Type)
local notation "B" => (Lp ℝ ⊤ μe : Type)
local notation "W" => (B × B × B)
local notation "Y" => (V →L[ℝ] ℝ)
local notation "Loc" => cirLocalSpatialForm hν hr ξ j heavy
local notation "Flux" => cirLocalHorizontalFluxCoefficientMap hν hr j heavy
local notation "K" => cirSpatialCoefficientPerturbationConstant hν hr ξ j heavy Flux

/-- The three horizontal coefficients enter by a fixed linear map
once the score of the price test has been chosen. -/
noncomputable def cirLocalFormVariation (L : B) : W →L[ℝ] V →L[ℝ] Y :=
  ((ContinuousLinearMap.compL ℝ V H Y) (cirCovarianceTest hν hr j heavy L)).comp Flux

theorem cirLocalFormVariation_sub (u v : W) (L σ q : B) :
    Loc u.1 u.2.1 u.2.2 L σ q - Loc v.1 v.2.1 v.2.2 L σ q =
      cirLocalFormVariation hν hr j heavy L (u-v) := by
  rw [cirLocalSpatialForm_sub_horizontal]
  change _ = (cirCovarianceTest hν hr j heavy L).comp (Flux (u-v))
  rw [map_sub]
  rfl

theorem norm_cirLocalFormVariation_le (d : W) (L : B) {M : ℝ} (hM : 0 ≤ M) (hL : ‖L‖ ≤ M) :
    ‖cirLocalFormVariation hν hr j heavy L d‖ ≤ K M * ‖d‖ := by
  have he := cirLocalFormVariation_sub hν hr ξ j heavy d 0 L 0 0
  rw [sub_zero] at he
  refine le_trans (le_of_eq (congrArg norm he.symm)) ?_
  have hz : ‖(0 : B)-0‖ ≤ ‖d‖ := by rw [sub_zero,norm_zero]; exact norm_nonneg _
  exact norm_cirLocalSpatialForm_sub_le hν hr ξ j heavy 0 d L L 0 0 0 0 hM
    (norm_nonneg d) ((norm_zero).trans_le hM) hL (by rw [sub_zero])
    (by rw [sub_self,norm_zero]; exact norm_nonneg _) hz hz

end DufetelleMath.MathematicalFinance
