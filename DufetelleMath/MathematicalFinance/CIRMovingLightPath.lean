/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingHeavyPath
import DufetelleMath.MathematicalFinance.CIRMovingFeedbackPath

/-! Continuity of the light form including rank feedback on each fixed graph vector. -/

open InnerProductSpace MeasureTheory TopologicalSpace
open scoped ENNReal RealInnerProductSpace

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance
attribute [local instance] cirMovingPrincipalFormGraphGroup cirMovingPrincipalFormGraphSpace

variable {ι : Type*} [TopologicalSpace ι]

open private continuous_flux_apply from DufetelleMath.MathematicalFinance.CIRMovingHeavyPath

variable [FirstCountableTopology ι] {ν rate a₀ a₁ r B : ℝ} (hν : 1 < ν) (hr : 0 < rate)
  (j : ℤ) [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j : ℝ) false)]
  {s : ι → CIRMovingSurfaceAt a₀ a₁ r} {d : ι → CIRMovingDriftAt B}
  (ξ : ℝ) (α : ι → ℝ) (ha : ∀ t, 0 ≤ α t) (hb : ∀ t, α t ≤ rate/4)

local notation "μ" => cirEnergyMeasure ν rate (j : ℝ) false
local notation "H" => (Lp ℝ 2 μ : Type)
local notation "V" => (cirClosedEnergyGraph ν rate μ : Type)
local notation "X" => cirClosedEnergyGraph_component ν rate μ 1
local notation "G" => cirMovingClosedVerticalGradient hν hr (j : ℝ) false
local notation "U" => cirMovingPriceCorrection hν hr (j : ℝ) false
local notation "W" => cirMovingFactorCorrection hν hr (j : ℝ) false

theorem continuous_cirMovingHorizontalCurrent_light
    (h : HasCIRMovingPricePath s d) (hα : Continuous α) (u : V) :
    Continuous (fun t => cirMovingHorizontalCurrent hν hr j false (s t) ξ (d t) (α t)
      (ha t) (hb t) u) := by
  have hj := (continuous_cirMovingRankFlux_between hν hr (j:ℝ) false false ha hb hα).clm_apply
    (continuous_const (y := X u))
  have hx := continuous_cirMovingHalfMap_apply μ h ((continuous_const (y := X u)).sub hj)
  have hg := continuous_cirMovingClosedVerticalGradient hν hr (j : ℝ) false hα
  have hc := continuous_cirMovingCrossMap_apply μ h ξ (hg.clm_apply (continuous_const (y := u)))
  have ht := continuous_cirMovingAffineDrift_apply hν hr (j : ℝ) false h u
  have hrank := continuous_cirMovingStateRank_apply hν hr (j:ℝ) false false ha hb h hα
    (continuous_const (y := cirClosedEnergyGraph_component ν rate μ 0 u))
  exact ((hx.add hc).add ht).sub hrank

theorem continuous_cirMovingCorrectedForm_light
    (h : HasCIRMovingPricePath s d) (t₀ : ι) (hα : Continuous α) (u : V) :
    Continuous (fun t => cirMovingCorrectedForm hν hr j false (s t) ξ (d t) (α t)
      (ha t) (hb t) u) := by
  have hf := continuous_cirMovingHorizontalCurrent_light hν hr j ξ α ha hb h hα u
  have hg := continuous_cirMovingClosedVerticalGradient hν hr (j : ℝ) false hα
  have hz := continuous_cirMovingClosedVerticalGradient hν hr (j : ℝ) false hα.neg
  have hu := continuous_cirMovingPriceCorrection hν hr (j : ℝ) false h t₀
  exact continuous_flux_apply hf
    ((continuous_const (y := ξ^2/2)).smul (hg.clm_apply (continuous_const (y := u))))
    ((continuous_const (y := X)).add hu) (hz.add (continuous_const (y := W)))

end DufetelleMath.MathematicalFinance
