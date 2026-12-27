/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.Overlap

/-!
# Uniform approximation of the scalar price law by its truncated common part
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5 (tests penalty penalty_pos)
variable {D : Market} {P : Parameters} {μ : ProbabilityMeasure (ℝ × ℝ)}
  {φ : ℕ → smoothCompactTests}

namespace Sequence
variable (F : Sequence D P μ φ)

open LSV.Interval (Cylinder Model)


def loss (R d t : ℝ) := 2-2*F.common R d t

variable {τ : ℝ} (hτ : τ ∈ Ioc 0 D.T)
include hτ

theorem loss_bound {R : ℝ} (hR : 0 < R) (d : ℝ) :
    ∀ᵐ s ∂volume.restrict (Icc τ D.T), ‖F.loss R d s‖ ≤ 2 := by
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  have hb := F.common_bounds hR d ⟨t,hτ.1.trans_le ht.1,ht.2⟩
  rw [loss,Real.norm_eq_abs,abs_le]
  change 0 ≤ F.common R d t ∧ F.common R d t ≤ 1 at hb
  constructor <;> linarith

theorem loss_integrable {R : ℝ} (hR : 0 < R) (d : ℝ) :
    IntegrableOn (F.loss R d) (Icc τ D.T) :=
  Integrable.of_bound (measurable_const.sub
    (measurable_const.mul (F.common_measurable R d))).aestronglyMeasurable 2
      (F.loss_bound hτ hR d)

theorem loss_large :
    Tendsto (fun R => ∫ t in Icc τ D.T, F.loss R 0 t) atTop (𝓝 0) := by
  have he : (0:ℝ) = ∫ _ in Icc τ D.T, (0:ℝ) := by simp
  nth_rw 1 [show 𝓝 (0:ℝ) = 𝓝 (∫ _ in Icc τ D.T, (0:ℝ)) from congrArg nhds he]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => 2)
    ((eventually_gt_atTop 0).mono fun _ h => (F.loss_integrable hτ h 0).aestronglyMeasurable)
    ((eventually_gt_atTop 0).mono fun _ h => F.loss_bound hτ h 0) (integrable_const _) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  have hh := (F.common_large ⟨t,hτ.1.trans_le ht.1,ht.2⟩).const_mul 2
  simpa only [loss,mul_one,sub_self] using (tendsto_const_nhds (x := (2:ℝ))).sub hh

theorem loss_small {R : ℝ} (hR : 0 < R) :
    Tendsto (fun d => ∫ t in Icc τ D.T, F.loss R d t) (𝓝[≥] 0)
      (𝓝 (∫ t in Icc τ D.T, F.loss R 0 t)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => 2)
    (Eventually.of_forall fun d => (F.loss_integrable hτ hR d).aestronglyMeasurable)
    (Eventually.of_forall fun d => F.loss_bound hτ hR d) (integrable_const _) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact tendsto_const_nhds.sub
    ((F.common_small hR ⟨t,hτ.1.trans_le ht.1,ht.2⟩).const_mul 2)

end Sequence

end
end LSV.Calibration.CIR
