/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.Mean

/-!
# Size-biased expectations remove the apparent singularity at small means
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5 (boundedTest)
namespace Stage
variable {ι : Type} [Fintype ι] (A : Stage ι)

open scoped BoundedContinuousFunction
variable (f : ℝ × ℝ →ᵇ ℝ)

def tilt (w : Inputs ι) :=
  (∫ y, (A.slice w).u y * (y * f (w.2.2,y)) ∂ray) / A.M w

theorem tilt_integrable (w : Inputs ι) :
    Integrable (fun y => (A.slice w).u y * (y * f (w.2.2,y))) ray := by
  simp only [← mul_assoc]
  exact (A.M_integrable w).mul_bdd
    (f.continuous.measurable.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    (ae_of_all _ fun _ => f.norm_coe_le_norm _)

theorem tilt_bound (w : Inputs ι) : ‖A.tilt f w‖ ≤ ‖f‖ := by
  rw [tilt,norm_div,Real.norm_of_nonneg (A.M_pos w).le,div_le_iff₀' (A.M_pos w)]
  apply (norm_integral_le_integral_norm _).trans
  rw [M,← integral_mul_const]
  apply integral_mono_ae (A.tilt_integrable f w).norm ((A.M_integrable w).mul_const _)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  have hp := mul_pos ((A.slice w).u_pos hy) hy
  rw [← mul_assoc,norm_mul,Real.norm_of_nonneg hp.le]
  exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) hp.le

theorem tilt_continuous : Continuous (A.tilt f) := by
  apply continuous_iff_continuousAt.mpr
  intro w
  refine ContinuousAt.div ?_ A.M_continuous.continuousAt (A.M_pos w).ne'
  apply (A.variation w).mean (fun z y => y * f (z.2.2,y)) _ _ (B := ‖f‖)
  · intro z y hy
    rw [abs_mul,abs_of_pos hy,mul_comm ‖f‖]
    exact mul_le_mul (by linarith) (f.norm_coe_le_norm _) (abs_nonneg _) (by positivity)
  · intro; fun_prop
  · intro y _; fun_prop

end Stage

end
end LSV.Calibration.CIR
