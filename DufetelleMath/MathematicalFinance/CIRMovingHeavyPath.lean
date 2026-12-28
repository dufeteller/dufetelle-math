/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingCurrentPath

/-! Continuity of the local heavy form on each fixed graph vector. -/

open InnerProductSpace MeasureTheory TopologicalSpace
open scoped ENNReal RealInnerProductSpace

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance
attribute [local instance] cirMovingPrincipalFormGraphGroup cirMovingPrincipalFormGraphSpace

variable {ι : Type*} [TopologicalSpace ι]

private theorem continuous_flux_apply {V H : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {X Y : ι → V →L[ℝ] H}
    {f g : ι → H} (hf : Continuous f) (hg : Continuous g)
    (hx : Continuous X) (hy : Continuous Y) :
    let I : H →L[ℝ] H →L[ℝ] ℝ := innerSL ℝ
    let P := (ContinuousLinearMap.compL ℝ V H ℝ).flip
    Continuous (fun t => (P (X t)) (I (f t)) + (P (Y t)) (I (g t))) := by
  intro I P
  exact ((P.continuous.comp hx).clm_apply (I.continuous.comp hf)).add
    ((P.continuous.comp hy).clm_apply (I.continuous.comp hg))

variable [FirstCountableTopology ι] {ν rate a₀ a₁ r B : ℝ} (hν : 1 < ν) (hr : 0 < rate)
  (j : ℤ) [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j : ℝ) true)]
  {s : ι → CIRMovingSurfaceAt a₀ a₁ r} {d : ι → CIRMovingDriftAt B}
  (ξ : ℝ) (α : ι → ℝ) (ha : ∀ t, 0 ≤ α t) (hb : ∀ t, α t ≤ rate/4)

local notation "μ" => cirEnergyMeasure ν rate (j : ℝ) true
local notation "H" => (Lp ℝ 2 μ : Type)
local notation "V" => (cirClosedEnergyGraph ν rate μ : Type)
local notation "X" => cirClosedEnergyGraph_component ν rate μ 1
local notation "G" => cirMovingClosedVerticalGradient hν hr (j : ℝ) true
local notation "U" => cirMovingPriceCorrection hν hr (j : ℝ) true
local notation "W" => cirMovingFactorCorrection hν hr (j : ℝ) true

theorem continuous_cirMovingHorizontalCurrent_heavy
    (h : HasCIRMovingPricePath s d) (hα : Continuous α) (u : V) :
    Continuous (fun t => cirMovingHorizontalCurrent hν hr j true (s t) ξ (d t) (α t)
      (ha t) (hb t) u) := by
  have hx := continuous_cirMovingHalfMap_apply μ h (continuous_const (y := X u))
  have hg := continuous_cirMovingClosedVerticalGradient hν hr (j : ℝ) true hα
  have hc := continuous_cirMovingCrossMap_apply μ h ξ (hg.clm_apply (continuous_const (y := u)))
  have ht := continuous_cirMovingAffineDrift_apply hν hr (j : ℝ) true h u
  refine ((hx.add hc).add ht).congr ?_
  intro t
  change _ = (s t).halfMap μ (X u - (0:H)) + (s t).crossMap μ ξ (G (α t) u) +
    cirMovingAffineDrift hν hr (j : ℝ) true (d t) u - (0:H)
  rw [sub_zero,sub_zero]
  rfl

theorem continuous_cirMovingCorrectedForm_heavy
    (h : HasCIRMovingPricePath s d) (t₀ : ι) (hα : Continuous α) (u : V) :
    Continuous (fun t => cirMovingCorrectedForm hν hr j true (s t) ξ (d t) (α t)
      (ha t) (hb t) u) := by
  have hf := continuous_cirMovingHorizontalCurrent_heavy hν hr j ξ α ha hb h hα u
  have hg := continuous_cirMovingClosedVerticalGradient hν hr (j : ℝ) true hα
  have hz := continuous_cirMovingClosedVerticalGradient hν hr (j : ℝ) true hα.neg
  have hu := continuous_cirMovingPriceCorrection hν hr (j : ℝ) true h t₀
  exact continuous_flux_apply hf
    ((continuous_const (y := ξ^2/2)).smul (hg.clm_apply (continuous_const (y := u))))
    ((continuous_const (y := X)).add hu) (hz.add (continuous_const (y := W)))

end DufetelleMath.MathematicalFinance
