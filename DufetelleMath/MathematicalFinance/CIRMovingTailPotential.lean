/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRUniformFluxCoefficientNorms
import Foundations.Analysis.ZeroTracePivotTraceMap

/-! The fixed-pivot factor potential absorbs the moving CIR tail costs. -/

open InnerProductSpace MeasureTheory
open scoped ENNReal RealInnerProductSpace

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

noncomputable local instance cirMovingTailGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirMovingTailGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

variable {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ) (heavy : Bool)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]

local notation "μ" => cirEnergyMeasure ν rate j heavy
local notation "V" => (cirClosedEnergyGraph ν rate μ : Type)
local notation "S" => cirClosedEnergyGraph_component ν rate μ 0
local notation "D" => cirClosedEnergyGraph_hardyMul hν hr j heavy false

/-- The factor-mass potential on the closed fixed-pivot CIR graph. -/
noncomputable def cirMovingTailPotential : V →L[ℝ] V →L[ℝ] ℝ := hilbertPivotMass D

/-- The potential is exactly the square of the weighted factor-mass
observation on the diagonal. -/
theorem cirMovingTailPotential_apply_self (u : V) :
    cirMovingTailPotential hν hr j heavy u u = ‖D u‖^2 := by
  change hilbertPivotMass D u u = _
  rw [hilbertPivotMass_apply,real_inner_self_eq_norm_sq]

/-- The potential is bounded in the fixed energy graph by the common
Hardy budget, at both factor weights and every price center. -/
theorem abs_cirMovingTailPotential_apply_le (u v : V) :
    |cirMovingTailPotential hν hr j heavy u v| ≤
      (cirHardyMultiplierBudget ν rate false)^2*‖u‖*‖v‖ := by
  let K := cirHardyMultiplierBudget ν rate false
  have hK : 0 ≤ K := Real.sqrt_nonneg _
  have hD (x : V) : ‖D x‖ ≤ K*‖x‖ := ((D).le_opNorm x).trans
    (mul_le_mul_of_nonneg_right (norm_cirClosedEnergyGraph_hardyMul_uniform_le hν hr j heavy false) (norm_nonneg _))
  change |hilbertPivotMass D u v| ≤ _
  rw [hilbertPivotMass_apply]
  exact (abs_real_inner_le_norm _ _).trans ((mul_le_mul (hD _) (hD _) (norm_nonneg _) (mul_nonneg hK (norm_nonneg _))).trans_eq
    (by change _ = K^2*‖u‖*‖v‖; ring))

/-- The decreasing exponential tilt absorbs any common quadratic tail
cost once its speed supplies at least that much fixed-pivot potential. -/
theorem cirMovingTailPotential_closes_garding (A : V →L[ℝ] V →L[ℝ] ℝ)
    {κ β C L : ℝ} (hL : C ≤ L/2)
    (hA : ∀ u, κ*‖u‖^2 ≤ A u u+β*‖S u‖^2+C*‖D u‖^2) :
    ∀ u : V, κ*‖u‖^2 ≤ (A+(L/2) • cirMovingTailPotential hν hr j heavy) u u+β*‖S u‖^2 := by
  intro u
  have he := cirMovingTailPotential_apply_self hν hr j heavy u
  have hU := mul_le_mul_of_nonneg_right hL (sq_nonneg ‖D u‖)
  rw [add_apply,smul_apply,add_apply,smul_apply,smul_eq_mul,he]
  linarith only [hA u,hU]

end DufetelleMath.MathematicalFinance
