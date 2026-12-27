/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.WeightedPoint

/-!
# Integrating the Lyapunov penalty and comparing the conditional mean to the potential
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

variable (w : Inputs ι) (B : Barrier A.P A.U)

theorem potential_controls_mean : 1 + A.M w ≤ 2*A.potential w := by
  have he : A.avg w (fun y => 1+y) = 1+A.M w := by
    rw [A.avg_add w (Mode.Growth.const _) Mode.Growth.id,avg_const]
    rfl
  rw [← he,potential,← integral_const_mul]
  refine integral_mono_ae (((Mode.Growth.const (1:ℝ)).add Mode.Growth.id).integrable w)
    ((A.potential_integrable w).const_mul _) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  rw [mul_left_comm (2:ℝ),mul_div_cancel₀ _ two_ne_zero]
  exact mul_le_mul_of_nonneg_left (A.U.growth y (le_of_lt hy)) ((A.slice w).u_pos hy).le

theorem vertical_upper {C : ℝ} (h : ∀ y > 0, B.drift y ≤ C) :
    A.vertical B w ≤ C := by
  refine le_trans ?_ (A.avg_const w C).le
  refine integral_mono_ae (A.drift_integrable B w) ((A.slice w).integrable.mul_const C) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  exact mul_le_mul_of_nonneg_left (h y hy) ((A.slice w).u_pos hy).le

theorem vertical_penalty {α b C c : ℝ} (ha : α < A.P.ν) (hb : 0 < b)
    (h : ∀ y > 0, B.drift y ≤ C-c*Weighted.R α b y) :
    A.vertical B w + c*(A.slice w).total α b ≤ C+c := by
  let S := A.slice w
  have hi := (S.radial ha hb).1.const_mul c
  have hj := A.drift_integrable B w
  have he : A.vertical B w + c*S.total α b ≤ A.avg w (fun _ => C+c) := by
    rw [vertical,Slice.total,← integral_const_mul,← integral_add hj hi]
    refine integral_mono_ae (hj.add hi) (S.integrable.mul_const _) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    change S.u y*B.drift y + c*S.budget α b y ≤ S.u y*(C+c)
    rw [Slice.budget]
    linarith only [mul_le_mul_of_nonneg_left (h y hy) (S.u_pos hy).le]
  rw [avg_const] at he
  exact he

end Stage

end
end LSV.Calibration.CIR
