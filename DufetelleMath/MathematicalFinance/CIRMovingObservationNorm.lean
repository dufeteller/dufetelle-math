/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRInverseTiltEnergyOperatorNorm
import DufetelleMath.MathematicalFinance.CIRUniformMarginalProjectionNorm
import DufetelleMath.MathematicalFinance.CIRMovingTimeWindow

/-! Uniform norm of the original-gamma observation on the conjugated
light graph. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open private axis damp slope inverseTilt_graph_ae from
  DufetelleMath.MathematicalFinance.CIRInverseTiltEnergyOperatorNorm

attribute [local instance] cirMovingPrincipalFormGraphGroup cirMovingPrincipalFormGraphSpace

variable {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ) (heavy : Bool)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]

local notation "μ" => cirEnergyMeasure ν rate j heavy
local notation "V" => (cirClosedEnergyGraph ν rate μ : Type)
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "H" => (Lp E 2 μ : Type)
local notation "D" => cirClosedEnergyGraph_hardyMul hν hr j heavy false
local notation "K" => cirHardyMultiplierBudget ν rate false

theorem norm_cirEnergyGraph_inverseTilt_uniform_le {α : ℝ} (ha : 0 ≤ α) (hb : α ≤ rate/4) :
    ‖cirEnergyGraph_inverseTilt hν hr j heavy α ha‖ ≤ cirMovingVerticalBudget ν rate := by
  have hd := norm_cirClosedEnergyGraph_hardyMul_uniform_le hν hr j heavy false
  have hk : 0 ≤ K := (norm_nonneg D).trans hd
  refine ContinuousLinearMap.opNorm_le_bound _ (show 0 ≤ 1+rate/8*K by positivity) fun u => ?_
  let P := (axis).compLpL 2 μ
  have hP₀ : ‖axis‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
    change ‖x • (PiLp.single 2 (2 : Fin 3) (1 : ℝ) : E)‖ ≤ 1*‖x‖
    rw [norm_smul,PiLp.norm_single,norm_one,mul_one,one_mul]
  have hP : ‖P‖ ≤ 1 := (ContinuousLinearMap.norm_compLpL_le (axis)).trans hP₀
  let y := (-α/2) • D u
  let U := cirEnergyGraph_inverseTilt hν hr j heavy α ha u
  have hU : ‖U.val‖ ≤ 1*‖u.val + P y‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [inverseTilt_graph_ae hν hr j heavy α ha u,Lp.coeFn_add u.val (P y),
      (axis).coeFn_compLpL y,Lp.coeFn_smul (-α/2) (D u),cirEnergyMeasure_ae_factor_pos hν j heavy]
      with z hu hsum hp hy hz
    change P y z = axis (y z) at hp
    change y z = (-α/2) * (D u z) at hy
    change ‖(cirEnergyGraph_inverseTilt hν hr j heavy α ha u).val z‖ ≤ _
    rw [hu,hsum,Pi.add_apply,hp,hy]
    have he : slope α z.2*(D u z) = damp α z.2 • (-α/2*(D u z)) := by
      change (-α/2)*damp α z.2*(D u z) = damp α z.2 * (-α/2*(D u z))
      ring
    rw [he,map_smul,← smul_add,norm_smul]
    have h₀ : ‖damp α z.2‖ ≤ 1 := by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) hz.le)
    exact mul_le_mul_of_nonneg_right h₀ (norm_nonneg _)
  have hy : ‖y‖ ≤ rate/8*(K*‖u‖) := by
    dsimp only [y]
    rw [norm_smul,neg_div,norm_neg,Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul (by linarith : α/2 ≤ rate/8) ((D).le_of_opNorm_le hd u)
      (norm_nonneg _) (by positivity)
  rw [one_mul] at hU
  have hz : ‖P y‖ ≤ rate/8*(K*‖u‖) := ((P.le_of_opNorm_le hP y).trans_eq (one_mul _)).trans hy
  refine (hU.trans (norm_add_le _ _)).trans ((add_le_add le_rfl hz).trans_eq ?_)
  change ‖u‖ + rate/8*(K*‖u‖) = (1+rate/8*K)*‖u‖
  ring

noncomputable def cirMovingObservationBudget (ν rate : ℝ) :=
  Real.sqrt (1+ν/(ν-1))*cirMovingVerticalBudget ν rate

theorem norm_cirMovingCenteredObservation_light_le
    [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]
    {α : ℝ} (ha : 0 ≤ α) (hb : α ≤ rate/4) :
    ‖cirMovingCenteredObservation hν hr j false α ha‖ ≤ cirMovingObservationBudget ν rate := by
  let P := cirConstantMarginalProjection hν hr j false
  have hp : ‖P‖ ≤ Real.sqrt (1+ν/(ν-1)) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun u => ?_
    exact (cirClosedConstantMeanLift hν hr j false).le_of_opNorm_le
      (norm_cirClosedConstantMeanLift_light_le hν hr j) u
  exact cirMovingComp_norm_le hp (norm_cirEnergyGraph_inverseTilt_uniform_le hν hr j false ha hb)

end DufetelleMath.MathematicalFinance
