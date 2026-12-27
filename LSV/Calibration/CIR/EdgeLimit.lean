/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.Compensation

/-!
# Vanishing integrated boundary error on a strip
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

namespace Profile
variable {ν : ℝ} (P : Profile ν)

theorem edge_limit : Tendsto P.edge (𝓝[>] 0) (𝓝 0) := by
  let G (r : ℝ) := (Iic (2*r)).indicator P.cost
  have hc : Integrable P.cost ray := P.energy
  have h : Tendsto (fun r => ∫ y, G r y ∂ray) (𝓝[>] 0) (𝓝 (∫ _ : ℝ, (0:ℝ) ∂ray)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun y => ‖P.cost y‖)
      (Eventually.of_forall fun r => (hc.indicator measurableSet_Iic).aestronglyMeasurable)
      (Eventually.of_forall fun r => ae_of_all _ fun y => norm_indicator_le_norm_self _ _)
      hc.norm ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds
      (half_pos (show 0 < y from hy)))] with r hr
    exact (indicator_of_notMem (show y ∉ Iic (2*r) from not_le.mpr (show 2*r < y by
      linarith [show r < y/2 from hr])) P.cost).symm
  rw [MeasureTheory.integral_zero] at h
  refine h.congr' (Eventually.of_forall fun r => ?_)
  unfold G ray edge
  rw [integral_indicator measurableSet_Iic,Measure.restrict_restrict measurableSet_Iic,
    Iic_inter_Ioi]

theorem edge_bound (r : ℝ) : P.edge r ≤ P.I :=
  integral_mono_measure (Measure.restrict_mono (fun _ h => h.1) le_rfl)
    ((ae_restrict_mem measurableSet_Ioi).mono (fun _ hy => P.cost_nonneg hy)) P.energy

def loss (r : ℝ) := P.M * ((√P.M)⁻¹ - P.approx r)^2

theorem loss_bound {r : ℝ} (hr : 0 < r) :
    ‖P.loss r / r‖ ≤ 2/ν^2 * P.edge r := by
  unfold loss
  have hm := P.mean_pos
  rw [Real.norm_eq_abs,abs_of_nonneg (div_nonneg (mul_nonneg hm.le (sq_nonneg _)) hr.le),
    div_le_iff₀ hr]
  exact (P.compensated_approx hr).trans_eq (by ring)

theorem loss_limit : Tendsto (fun r => P.loss r / r) (𝓝[>] 0) (𝓝 0) := by
  have ht := P.edge_limit.const_mul (2/ν^2)
  rw [mul_zero] at ht
  exact squeeze_zero_norm' (eventually_mem_nhdsWithin.mono fun _ hr => P.loss_bound hr) ht

/-- Under (1.4) the approximation cost Uᵣ is little-o of r. The measure
on sections can include the price density and bounded coefficient weights. -/
theorem integrated_error {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (F : Ω → Profile ν) (hi : Integrable (fun z => (F z).I) μ)
    (hm : ∀ r > 0, AEStronglyMeasurable (fun z => (F z).loss r) μ) :
    Tendsto (fun r => (∫ z, (F z).loss r ∂μ) / r) (𝓝[>] 0) (𝓝 0) := by
  simp_rw [← integral_div]
  have ht := tendsto_integral_filter_of_dominated_convergence (μ := μ)
    (F := fun r z => (F z).loss r / r) (f := fun _ => (0:ℝ)) (l := 𝓝[>] (0:ℝ))
    (fun z => 2/ν^2 * (F z).I)
    (eventually_mem_nhdsWithin.mono fun _ hr => ((hm _ hr).aemeasurable.div_const _).aestronglyMeasurable)
    (eventually_mem_nhdsWithin.mono fun _ hr => ae_of_all _ fun z =>
      ((F z).loss_bound hr).trans (mul_le_mul_of_nonneg_left ((F z).edge_bound _) (by positivity)))
    (hi.const_mul _) (ae_of_all _ fun z => (F z).loss_limit)
  simpa only [MeasureTheory.integral_zero] using ht

end Profile

end
end LSV.Calibration.CIR
