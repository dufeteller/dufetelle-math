/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRUniformFluxCoefficientNorms

/-! The conjugated vertical derivative on each closed stationary energy graph. -/

open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1300000

namespace DufetelleMath.MathematicalFinance

noncomputable local instance cirMovingGradientGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirMovingGradientGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

variable {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ) (heavy : Bool)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]

local notation "μe" => cirEnergyMeasure ν rate j heavy
local notation "V" => (cirClosedEnergyGraph ν rate μe : Type)
local notation "H" => (Lp ℝ 2 μe : Type)
local notation "D" => cirClosedEnergyGraph_component ν rate μe 2
local notation "S" => cirClosedEnergyGraph_component ν rate μe 0
local notation "M" => cirClosedEnergyGraph_hardyMul hν hr j heavy false

/-- The factor derivative of the moving density, multiplied by the half
exponential tilt, is represented in the fixed graph by this bounded map. -/
noncomputable def cirMovingClosedVerticalGradient (α : ℝ) : V →L[ℝ] H := D-(α/2) • M

/-- The correction to the conjugated derivative is exactly half the tilt
times the square-root-factor mass on the closed graph. -/
theorem cirMovingClosedVerticalGradient_ae (α : ℝ) (v : V) :
    cirMovingClosedVerticalGradient hν hr j heavy α v =ᵐ[μe] fun z =>
      D v z-(α/2)*(Real.sqrt z.2*S v z) := by
  filter_upwards [Lp.coeFn_sub (D v) ((α/2) • M v),Lp.coeFn_smul (α/2) (M v),
    cirClosedEnergyGraph_hardyMul_ae hν hr j heavy false v] with z hsub hsmul hm
  change (D v-(α/2) • M v : H) z = _
  rw [hsub,Pi.sub_apply,hsmul,Pi.smul_apply,smul_eq_mul,hm]
  rfl

/-- Changing the tilt changes the vertical coordinate by a bounded operator
with uniform Lipschitz constant at both stationary weights. -/
theorem norm_cirMovingClosedVerticalGradient_sub_le (α β : ℝ) :
    ‖cirMovingClosedVerticalGradient hν hr j heavy α-cirMovingClosedVerticalGradient hν hr j heavy β‖ ≤
      (|α-β|/2)*cirHardyMultiplierBudget ν rate false := by
  let F := cirMovingClosedVerticalGradient hν hr j heavy
  have he : F α-F β = ((β-α)/2) • M := by
    change D-(α/2) • M-(D-(β/2) • M) = _
    rw [sub_sub_sub_cancel_left]
    exact (sub_smul (β/2) (α/2) M).symm.trans (congrArg (fun c : ℝ => c • M) (by ring))
  change ‖F α-F β‖ ≤ _
  rw [he,norm_smul,Real.norm_eq_abs,abs_div,abs_of_pos (by norm_num : (0 : ℝ) < 2),abs_sub_comm β α]
  exact mul_le_mul_of_nonneg_left (norm_cirClosedEnergyGraph_hardyMul_uniform_le hν hr j heavy false) (by positivity)

end DufetelleMath.MathematicalFinance
