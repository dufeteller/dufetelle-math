/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingPrincipalMargin
import DufetelleMath.MathematicalFinance.CIRMovingPrincipalTail

/-! Common unshifted bounds. The light equation is centered for the
original gamma law. The local heavy equation has no centering hypothesis
and takes its rank source from the light solution. -/

open MeasureTheory
open scoped ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

variable {ν rate a₀ a₁ r : ℝ} (hν : 1 < ν) (hr : 0 < rate)
  (s : CIRMovingSurfaceAt a₀ a₁ r) (ξ : ℝ)

/-- The fixed comparison mass coefficient. -/
noncomputable def cirMovingPrincipalMass (ν rate a₀ a₁ r ξ : ℝ) :=
  (Real.sqrt a₁ * |ξ| * cirVerticalMomentCost ν rate)^2 / cirMovingPriceMargin ν rate a₀ r

include s in
theorem cirMovingPriceMargin_le :
    cirMovingPriceMargin ν rate a₀ r ≤ (1-r)/2 * a₀ := by
  have hc : 1 ≤ cirMovingGradientConstant ν rate := by
    unfold cirMovingGradientConstant
    exact le_add_of_nonneg_right (by positivity)
  have he : a₀/(cirMovingGradientConstant ν rate)^2 ≤ a₀ :=
    div_le_self s.positive.le (one_le_pow₀ hc)
  exact mul_le_mul_of_nonneg_left he (div_nonneg (sub_nonneg.mpr s.gap.le) (by norm_num))

/-- The diagonal at zero vertical shift of the local form, with no
rank correction. This is the comparison used for the heavy equation. -/
theorem cirMovingPrincipalForm_local_lower (j : ℝ) (heavy : Bool)
    [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]
    (u : cirClosedEnergyGraph ν rate (cirEnergyMeasure ν rate j heavy)) :
    let μ := cirEnergyMeasure ν rate j heavy
    let X := cirClosedEnergyGraph_component ν rate μ 1 u
    let Y := cirClosedEnergyGraph_component ν rate μ 2 u
    (1-r)/2*(a₀*‖X‖^2+ξ^2*‖Y‖^2) ≤ cirMovingPrincipalForm hν hr j heavy s ξ 0 0 u u := by
  intro μ X Y
  rw [cirMovingPrincipalForm_base,zero_apply,sub_zero]
  have h := cirSurfacePrincipalEnergy_coercivity X Y (ξ := ξ) s.positive.le
    ((s.measurable_a.comp measurable_fst).aestronglyMeasurable)
    (ae_of_all _ fun z => s.bounds z.1) s.gap.le
    ((s.measurable_ρ.comp measurable_fst).aestronglyMeasurable)
    (ae_of_all _ fun z => s.correlation z.1)
  refine h.trans (le_of_eq (integral_congr_ae ?_))
  exact ae_of_all _ fun z => by
    change s.a z.1/2*(X z)^2 + s.ρ z.1*Real.sqrt (s.a z.1)*ξ*X z*Y z + ξ^2/2*(Y z)^2 =
      s.a z.1/2*X z*X z + s.ρ z.1*Real.sqrt (s.a z.1)*ξ*X z*Y z + ξ^2/2*(Y z)^2
    rw [sq,mul_assoc (s.a z.1/2)]

variable (j : ℤ) (heavy : Bool)

local notation "μ" => cirEnergyMeasure ν rate (j : ℝ) heavy
local notation "H" => (Lp ℝ 2 μ : Type)
local notation "V" => (cirClosedEnergyGraph ν rate μ : Type)
local notation "S" => cirClosedEnergyGraph_component ν rate μ 0
local notation "X" => cirClosedEnergyGraph_component ν rate μ 1
local notation "Y" => cirClosedEnergyGraph_component ν rate μ 2
local notation "p" => cirMovingPriceMargin ν rate a₀ r
local notation "β" => cirMovingPrincipalMass ν rate a₀ a₁ r ξ

/-- Only the centered light equation incorporates the feedback
projection in its principal operator. -/
noncomputable def cirMovingPrincipalRank (α : ℝ) (hα : 0 ≤ α) (ha : α ≤ rate/4) : H →L[ℝ] H :=
  if heavy then 0 else cirMovingRankFlux hν hr (j : ℝ) heavy α hα ha

variable [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j : ℝ) heavy)]

theorem cirMovingPrincipalForm_both_base (α : ℝ) (hα : 0 ≤ α)
    (ha : α ≤ cirMovingPrincipalRadius hν hr a₀ a₁ r) (hstrip : α ≤ rate/4) (u : V)
    (hu : heavy = false → cirMovingCenteredObservation hν hr (j : ℝ) heavy α hα u = 0) :
    let J := cirMovingPrincipalRank hν hr j heavy α hα hstrip
    p/2*‖X u‖^2 + (1-r)/2*ξ^2*‖Y u‖^2 - β*‖S u‖^2 ≤
      cirMovingPrincipalForm hν hr (j : ℝ) heavy s ξ J 0 u u := by
  cases heavy
  · intro J
    rw [cirMovingPrincipalForm_base]
    exact cirMovingPrincipal_garding hν hr j ξ s.positive s.measurable_a s.bounds s.gap
      s.measurable_ρ s.correlation α hα ha u (hu rfl)
  · intro J
    let C := cirClosedEnergyGraph_component ν rate (cirEnergyMeasure ν rate (j : ℝ) true)
    have h := cirMovingPrincipalForm_local_lower hν hr s ξ (j : ℝ) true u
    have hp : 0 < p := cirMovingPriceMargin_pos s.positive s.gap
    have hb : 0 ≤ β := by unfold cirMovingPrincipalMass; positivity
    have hx := mul_le_mul_of_nonneg_right
      ((half_le_self hp.le).trans (cirMovingPriceMargin_le (ν := ν) (rate := rate) s)) (sq_nonneg ‖C 1 u‖)
    refine le_trans ?_ h
    dsimp only [C] at hx
    linarith only [hx,mul_nonneg hb (sq_nonneg ‖C 0 u‖)]

end DufetelleMath.MathematicalFinance
