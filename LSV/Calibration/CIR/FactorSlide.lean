/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.FactorSlope

/-!
# A one-sided translation bound including the boundary layer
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


variable (hp : B.Polynomial) {r d : ℝ} (hr : 0 < r) (hd : 0 ≤ d)
include hp hr hd

theorem factor_slide {y : ℝ} (hy : r ≤ y) :
    |(A.slice w).u (y+d)-(A.slice w).u y| ≤
      slopeBound A.P A.U.mode r*(∫ z in Ioc y (y+d), A.verticalBudget w B z) := by
  let c := slopeBound A.P A.U.mode r
  let J := Ioc y (y+d)
  have he := le_add_of_nonneg_right (a := y) hd
  have hb : IntegrableOn (fun z => c*A.verticalBudget w B z) J :=
    ((A.verticalBudget_data w B hp).2.1.const_mul c).integrableOn
  have hm : Measurable (A.verticalSlope w B) :=
    (A.slice w).measurable_u.mul ((measurable_const.div measurable_id).add
      (A.g_growth w B hp).measurable)
  have hh : ∀ᵐ z ∂volume.restrict J, ‖A.verticalSlope w B z‖ ≤ c*A.verticalBudget w B z := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
    rw [Real.norm_eq_abs]
    exact A.vertical_slope_bound w B hr (hy.trans hz.1.le)
  have hi := hb.mono' hm.aestronglyMeasurable hh
  have hc : ContinuousOn (A.slice w).u (Icc y (y+d)) :=
    fun z hz => (A.vertical_derivative w B (hr.trans_le (hy.trans hz.1))).continuousAt.continuousWithinAt
  have ht := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le he hc
    (fun z hz => A.vertical_derivative w B (hr.trans_le (hy.trans hz.1.le)))
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le he).mpr hi)
  rw [← ht,intervalIntegral.integral_of_le he,← Real.norm_eq_abs,← integral_const_mul]
  exact (norm_integral_le_integral_norm _).trans (integral_mono_ae hi.norm hb hh)

theorem factor_drop (y : ℝ) :
    (A.slice w).outside y - (A.slice w).outside (y+d) ≤
      (Iio r).indicator (A.slice w).outside y +
        slopeBound A.P A.U.mode r*(∫ z in Ioc y (y+d), A.verticalBudget w B z) := by
  by_cases h : y < r
  · rw [indicator_of_mem (show y ∈ Iio r from h)]
    exact (sub_le_self _ ((A.slice w).outside_nonneg _)).trans (le_add_of_nonneg_right
      (mul_nonneg (slopeBound_pos _ _ hr).le (integral_nonneg (A.verticalBudget_nonneg w B))))
  have hy := hr.trans_le (le_of_not_gt h)
  rw [indicator_of_notMem (show y ∉ Iio r from h),zero_add,Slice.outside,
    indicator_of_mem (mem_Ioi.mpr hy),indicator_of_mem (mem_Ioi.mpr (add_pos_of_pos_of_nonneg hy hd))]
  exact (le_abs_self _).trans ((abs_sub_comm _ _).trans_le (A.factor_slide w B hp hr hd (le_of_not_gt h)))

theorem factor_distance :
    (∫ y, |(A.slice w).outside (y+d) - (A.slice w).outside y|) ≤
      2*((A.slice w).low r + slopeBound A.P A.U.mode r*(d*(1+A.I w B))) := by
  let S := A.slice w
  let c := slopeBound A.P A.U.mode r
  obtain ⟨hm,hi,he⟩ := A.verticalBudget_data w B hp
  obtain ⟨hj,hj'⟩ := Window.line_slide hm hi hd
  obtain ⟨hk,hk'⟩ := Window.translate S.outside_integrable d
  have hl := S.outside_integrable.indicator (measurableSet_Iio (a := r))
  have hl' : (∫ y, (Iio r).indicator S.outside y) = S.low r := by
    rw [Slice.low,ray,← integral_indicator measurableSet_Ioi]
    exact integral_congr_ae (ae_of_all _ fun y => by
      by_cases h : y ∈ Ioi (0:ℝ) <;> by_cases hy : y ∈ Iio r <;> simp [Slice.outside,h,hy])
  have hg := (hl.fun_add (hj.const_mul c)).const_mul 2
  refine (integral_mono (hk.sub S.outside_integrable).abs
    (hg.fun_add (hk.sub S.outside_integrable)) (fun y => ?_)).trans_eq ?_
  · simp only [Pi.sub_apply]
    have hb := A.factor_drop w B hp hr hd y
    have hn : 0 ≤ (Iio r).indicator S.outside y :=
      indicator_nonneg (fun _ _ => S.outside_nonneg _) y
    have ht := mul_nonneg (slopeBound_pos A.P A.U.mode hr).le
      (integral_nonneg (μ := volume.restrict (Ioc y (y+d))) (A.verticalBudget_nonneg w B))
    apply abs_sub_le_iff.mpr
    dsimp only [c,S] at *
    constructor <;> linarith
  rw [integral_add hg (hk.sub S.outside_integrable)]
  simp only [Pi.sub_apply]
  rw [integral_sub hk S.outside_integrable,hk',sub_self,add_zero,integral_const_mul,
    integral_add hl (hj.const_mul c),hl',integral_const_mul,hj',he]

end Stage

end
end LSV.Calibration.CIR
