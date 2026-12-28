/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingClosedVerticalGradient
import DufetelleMath.MathematicalFinance.CIRMovingTailPotential

/-! Exact vertical form defect after conjugation to the fixed pivot. -/

open InnerProductSpace MeasureTheory
open scoped ENNReal RealInnerProductSpace

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1300000

namespace DufetelleMath.MathematicalFinance

noncomputable local instance cirMovingVerticalFormGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirMovingVerticalFormGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

variable {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ) (heavy : Bool)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]

local notation "μe" => cirEnergyMeasure ν rate j heavy
local notation "V" => (cirClosedEnergyGraph ν rate μe : Type)
local notation "H" => (Lp ℝ 2 μe : Type)
local notation "D" => cirClosedEnergyGraph_component ν rate μe 2
local notation "M" => cirClosedEnergyGraph_hardyMul hν hr j heavy false
local notation "G" => cirMovingClosedVerticalGradient hν hr j heavy

/-- The state and test gradients have opposite shifts. On the diagonal
these shifts cancel the mixed inner products and leave exactly a tail mass. -/
theorem cirMovingClosedVerticalGradient_inner_opposite (α : ℝ) (u : V) :
    ⟪G α u,G (-α) u⟫_ℝ = ‖D u‖^2-(α/2)^2*‖M u‖^2 := by
  let x : H := D u
  let y : H := M u
  let c := α/2
  have h₀ : G α u = x-c • y := rfl
  have h₁ : G (-α) u = x+c • y := by
    change x-(-α/2) • y = x+c • y
    rw [neg_div,neg_smul,sub_neg_eq_add]
  rw [h₀,h₁,inner_sub_left,inner_add_right,inner_add_right,real_inner_smul_right,
    real_inner_smul_left,real_inner_smul_left,real_inner_smul_right,real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq,real_inner_comm x y]
  ring

/-- In the light vertical diffusion, adding the fixed-pivot tail potential
covers the entire shift cost once the half speed dominates the exact coefficient. -/
theorem cirMovingLightVerticalForm_tail_control (α ξ L : ℝ) (u : V)
    (hL : (ξ^2/2)*(α/2)^2 ≤ L/2) :
    (ξ^2/2)*‖D u‖^2 ≤ (ξ^2/2)*⟪G α u,G (-α) u⟫_ℝ+
      (L/2)*cirMovingTailPotential hν hr j heavy u u := by
  rw [cirMovingClosedVerticalGradient_inner_opposite hν hr j heavy α u,
    cirMovingTailPotential_apply_self]
  have he := mul_le_mul_of_nonneg_right hL (sq_nonneg ‖M u‖)
  linarith only [he]

end DufetelleMath.MathematicalFinance
