/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingMarginalTaylor
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.TangentCone.Real

/-! Right tangent of the original-gamma moving kernel on the fixed pivot. -/

open Asymptotics Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2300000

namespace DufetelleMath.MathematicalFinance

noncomputable local instance cirMovingKernelTangentGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirMovingKernelTangentGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

variable {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ) (heavy : Bool)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]

local notation "ν₀" => lt_trans zero_lt_one hν
local notation "μe" => cirEnergyMeasure ν rate j heavy
local notation "w" => volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight j)
local notation "V" => (cirClosedEnergyGraph ν rate μe : Type)
local notation "W" => (Lp ℝ 2 w : Type)
local notation "M" => cirClosedEnergyMarginal hν hr j heavy
local notation "K" => cirClosedEnergyFactorMoment hν hr j heavy (memLp_cirGammaFactor ν₀ hr) 0
local notation "P[" a "," h "]" => (M).comp (cirEnergyGraph_inverseTilt hν hr j heavy a h)
local notation "Q[" a "," h "]" => cirMovingCenteredObservation hν hr j heavy a h

/-- The moving marginal expansion holds in operator norm on the fixed
physical energy graph, at both factor weights. -/
theorem norm_cirMovingCenteredObservation_remainder_zero_le (α : ℝ) (hα : 0 ≤ α) :
    let y₂ := (memLp_cirGammaFactorSq ν₀ hr).toLp (fun y : ℝ => y^2)
    ‖P[α,hα]-P[0,le_rfl]+(α/2) • K‖ ≤ (α^2/8)*‖y₂‖ := by
  intro y₂
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
  simpa only [add_apply,sub_apply,
    smul_apply,ContinuousLinearMap.comp_apply] using
    norm_cirClosedEnergyMarginal_inverseTilt_remainder_zero_le hν hr j heavy α hα u

/-- The moving marginal is right differentiable in operator norm at zero tilt. -/
theorem hasDerivWithinAt_cirMovingCenteredObservation_zero :
    let f (α : ℝ) := if h : 0 ≤ α then P[α,h] else P[0,le_rfl]
    HasDerivWithinAt f ((-(1/2 : ℝ)) • K) (Ici 0) 0 := by
  intro f
  let y₂ := (memLp_cirGammaFactorSq ν₀ hr).toLp (fun y : ℝ => y^2)
  let remainder (α : ℝ) := f α-f 0-α • ((-(1/2 : ℝ)) • K)
  have hB : remainder =O[𝓝[Ici (0 : ℝ)] 0] (fun α : ℝ => α^2) := by
    refine Asymptotics.isBigO_iff.mpr ⟨‖y₂‖/8, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with α hα
    have hp : 0 ≤ α := hα
    have hz : f 0 = P[0,le_rfl] := dite_eq_left le_rfl
    have hαf : f α = P[α,hp] := dite_eq_left hp
    change ‖f α-f 0-α • ((-(1/2 : ℝ)) • K)‖ ≤ _
    have he : α • ((-(1/2 : ℝ)) • K) = -((α/2) • K) := by
      rw [smul_smul,show α * -(1/2 : ℝ) = -(α/2) by ring]
      ext u : 1
      simpa only [smul_apply,neg_apply] using (neg_smul (α/2) (K u))
    rw [hz,hαf,he,sub_neg_eq_add,Real.norm_of_nonneg (sq_nonneg _)]
    exact (norm_cirMovingCenteredObservation_remainder_zero_le hν hr j heavy α hp).trans_eq (by ring)
  apply hasDerivWithinAt_iff_isLittleO.mpr
  have hLittle := hB.trans_isLittleO ((isLittleO_pow_id (by decide : 1 < 2)).mono nhdsWithin_le_nhds)
  simpa only [sub_zero] using hLittle

/-- Along a right differentiable curve in the moving centered kernel,
the initial marginal of the tangent is half the first factor moment. -/
theorem cirMovingCenteredKernel_tangent_marginal {u : ℝ → V} {v : V}
    (hu : HasDerivWithinAt u v (Ici 0) 0)
    (hz : ∀ α (h : 0 ≤ α), Q[α,h] (u α) = 0) :
    P[0,le_rfl] v = (1/2 : ℝ) • K (u 0) := by
  let f (α : ℝ) := if h : 0 ≤ α then P[α,h] else P[0,le_rfl]
  have hD : HasDerivWithinAt f ((-(1/2 : ℝ)) • K) (Ici 0) 0 :=
    hasDerivWithinAt_cirMovingCenteredObservation_zero hν hr j heavy
  have hF := hD.clm_apply hu
  have hZero : HasDerivWithinAt (fun α => f α (u α)) (0 : W) (Ici 0) 0 :=
    (hasDerivWithinAt_const 0 (Ici 0) (0 : W)).congr_of_mem (fun α hα => by
      have hp : 0 ≤ α := hα
      change f α (u α) = 0
      rw [show f α = P[α,hp] from dite_eq_left hp]
      exact (cirConstantMarginalProjection_apply_eq_zero_iff hν hr j heavy _).mp (hz α hp)) (self_mem_Ici (a := (0 : ℝ)))
  have hdiff := uniqueDiffWithinAt_Ici (0 : ℝ)
  have he := hF.derivWithin hdiff
  rw [hZero.derivWithin hdiff] at he
  have h0 : f 0 = P[0,le_rfl] := dite_eq_left le_rfl
  rw [h0,smul_apply,neg_smul] at he
  apply eq_of_sub_eq_zero
  rw [sub_eq_add_neg,add_comm]
  exact he.symm

end DufetelleMath.MathematicalFinance
