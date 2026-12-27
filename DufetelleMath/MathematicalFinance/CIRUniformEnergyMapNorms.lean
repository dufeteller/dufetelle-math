/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRHeavyRankMoments
import DufetelleMath.MathematicalFinance.CIRStationaryEnergyBudgets

/-! Uniform-in-center bounds for the physical coordinate and factor maps. -/

open MeasureTheory
open scoped ENNReal

set_option autoImplicit false
set_option maxHeartbeats 950000

namespace DufetelleMath.MathematicalFinance

noncomputable local instance cirUniformEnergyMapGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirUniformEnergyMapGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

/-- Each jet coordinate is a contraction in the Hilbert graph norm. -/
theorem norm_cirClosedEnergyGraph_component_op_le {ν rate : ℝ} {μ : Measure (ℝ × ℝ)}
    [IsLocallyFiniteMeasure μ] (i : Fin 3) : ‖cirClosedEnergyGraph_component ν rate μ i‖ ≤ 1 := by
  let A := PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 3 => ℝ) i
  have hA : ‖A‖ ≤ 1 := A.opNorm_le_bound zero_le_one (fun ξ => by
    rw [one_mul]
    exact PiLp.norm_apply_le ξ i)
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => ?_
  change ‖A.compLpL 2 μ u.val‖ ≤ 1*‖u.val‖
  exact ((A.compLpL 2 μ).le_opNorm _).trans (mul_le_mul_of_nonneg_right
    ((A.norm_compLpL_le (p := 2) (μ := μ)).trans hA) (norm_nonneg _))

section

variable {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ) (heavy : Bool)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]

local notation "μ" => cirEnergyMeasure ν rate j heavy

/-- The closed Hardy multipliers have norm bounds independent of the price
center and valid at both factor weights. -/
theorem norm_cirClosedEnergyGraph_hardyMul_uniform_le (inverse : Bool) :
    ‖cirClosedEnergyGraph_hardyMul hν hr j heavy inverse‖ ≤
      Real.sqrt (if inverse then 2*rate/(ν-1)+4/(ν-1)^2 else 2*(ν+1)/rate+4/rate^2) := by
  have h₀ : ‖cirClosedEnergyGraph_hardyMul hν hr j heavy inverse‖ ≤ Real.sqrt
      ((if inverse then 2*rate/(ν-1) else 2*(if heavy then ν+1 else ν)/rate)+
        (if inverse then 4/(ν-1)^2 else 4/rate^2)) := by
    unfold cirClosedEnergyGraph_hardyMul
    exact LinearMap.mkContinuous_norm_le _ (Real.sqrt_nonneg _) _
  refine h₀.trans (Real.sqrt_le_sqrt ?_)
  cases inverse <;> cases heavy <;> simp only [Bool.false_eq_true,ite_false,ite_true,add_le_add_iff_right,le_refl]
  exact div_le_div_of_nonneg_right (by linarith) hr.le

/-- The normalized moment and its horizontal derivative have operator
norm bounds independent of the price center. -/
theorem norm_cirClosedEnergyNormalizedMoments_op_le :
    ‖cirClosedEnergyFactorMoment hν hr j heavy (cirGammaFactorMoment_memLp hν hr).1 0‖ ≤ Real.sqrt (1+1/ν) ∧
    ‖cirClosedEnergyFactorMoment hν hr j heavy (cirGammaFactorMoment_memLp hν hr).2 1‖ ≤ 1 := by
  have hCoord (i : Fin 3) (u : cirClosedEnergyGraph ν rate μ) :
      ‖cirClosedEnergyGraph_component ν rate μ i u‖ ≤ ‖u‖ := by
    simpa only [one_mul] using (cirClosedEnergyGraph_component ν rate μ i).le_of_opNorm_le
      (norm_cirClosedEnergyGraph_component_op_le i) u
  refine ⟨ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun u => ?_,
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => ?_⟩
  · exact (cirClosedEnergyNormalizedMoments_norm_le hν hr j heavy u).1.trans
      (mul_le_mul_of_nonneg_left (hCoord 0 u) (Real.sqrt_nonneg _))
  · rw [one_mul]
    exact (cirClosedEnergyNormalizedMoments_norm_le hν hr j heavy u).2.trans (hCoord 1 u)

omit [IsLocallyFiniteMeasure μ] in
/-- The heavy gamma moment bounds also bound both rank-one lifts at the
light weight, uniformly in the center. -/
theorem norm_cirRankOneFactorLift_uniform_le (inverse : Bool) :
    ‖cirRankOneFactorLift hν hr j heavy inverse‖ ≤
      Real.sqrt (if inverse then ν/(ν-1)+ν/rate else 1+(ν+1)/rate) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro u
  cases heavy
  · refine (cirRankOneFactorLift_light_norm_le hν hr j inverse u).trans
      (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    cases inverse
    · simp only [Bool.false_eq_true,ite_false]
      simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt
        (show (1 : ℝ) ≤ 1+(ν+1)/rate from le_add_of_nonneg_right (by positivity))
    · simp only [ite_true]
      exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (show 0 ≤ ν/rate by positivity))
  · exact cirRankOneFactorLift_heavy_norm_le hν hr j inverse u

end

end DufetelleMath.MathematicalFinance
