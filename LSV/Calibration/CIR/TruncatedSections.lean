/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.TruncatedDerivative

/-!
# Bounded tests and a derivative bound independent of the truncation radius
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

variable (t : Ioi (0:ℝ)) (v : ι → ℝ)

open Truncation
variable {r : ℝ}


theorem proxy_bound (hr : 0 < r) : ∃ K, ∀ x, ‖A.proxy (t,v,x) r‖ ≤ K := by
  have hc : Continuous (fun x => A.proxy (t,v,x) r) :=
    continuous_iff_continuousAt.mpr fun x => (A.proxy_diff t v hr x).continuousAt
  obtain ⟨B,hB⟩ := A.support_compact.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max B ‖A.proxy (t,0,0) r‖,fun x => ?_⟩
  by_cases hx : x ∈ A.supportSet
  · exact (hB x hx).trans (le_max_left ..)
  rw [proxy,M,massR,avg,A.slice_outside t v hx]
  exact le_max_right ..

theorem motion_meas (hr : 0 < r) : Measurable (fun x => A.motion (t,v,x) r) := by
  rw [← show deriv (fun z => A.proxy (t,v,z) r) = _ from funext fun x => (A.proxy_diff t v hr x).deriv]
  exact measurable_deriv _

variable (hw : A.U.mode = .plain)
include hw

theorem plain_score_bound : ∃ K ≥ 0, ∀ x, ∀ y > 0, |A.xScore (t,v,x) y| ≤ K := by
  let C := A.horizontal t v
  obtain ⟨D,hD,hd⟩ := C.bound
  obtain ⟨B,hb⟩ := A.logM_bound t v hw
  have hn : 0 < t.val := t.property
  refine ⟨2*D/t.val+|B|,by positivity,fun x y hy => ?_⟩
  have hs : (C.S x).scale y = t.val := by
    change t.val*A.U.mode.w y = _
    rw [hw,Mode.w,mul_one]
  have hl := C.slope_bound hd x hy
  rw [hs] at hl
  change |C.f x y-C.logM x| ≤ _
  rw [Curve.f,C.shift_zero x hw,sub_zero]
  exact (abs_sub _ _).trans (add_le_add hl ((hb x).trans (le_abs_self _)))

theorem motion_bound : ∃ K ≥ 0, ∀ r > 0, ∀ x, |A.motion (t,v,x) r| ≤ K := by
  obtain ⟨K,hk,h⟩ := A.plain_score_bound t v hw
  refine ⟨K,hk,fun r hr x => ?_⟩
  have ha := cut_growth (m := A.U.mode) A.P.positive hr
  have hd := A.denom_pos (t,v,x) hr
  rw [motion,abs_div,abs_neg,abs_of_pos hd,div_le_iff₀ hd]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (mul_pos hr (A.M_pos _)).le) hk)
  rw [massR,← A.avg_const_mul (t,v,x)]
  rw [workR,← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (((Mode.Growth.const K).mul ha).integrable (t,v,x)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  have hp := ((A.slice (t,v,x)).u_pos hy).le
  have hc := (cut_bounds A.P.positive hr hy).1
  rw [norm_mul,Real.norm_of_nonneg hp,norm_mul,Real.norm_of_nonneg hc,Real.norm_eq_abs,
    mul_comm K]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h x y hy) hc) hp
theorem proxy_section (hr : 0 < r) :
    LSV.Interval.SectionDerivative univ (fun z => A.proxy (t,v,z) r)
      (fun z => A.motion (t,v,z) r) := by
  obtain ⟨K,hk,h⟩ := A.motion_bound t v hw
  have hl : LipschitzWith ⟨K,hk⟩ (fun z => A.proxy (t,v,z) r) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_eq_norm,dist_eq_norm]
    exact (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun u _ => (A.proxy_diff t v hr u).hasDerivWithinAt) (fun u _ => h r hr u)
      (mem_univ y) (mem_univ x)
  exact ⟨_,EventuallyEq.rfl,fun _ _ _ _ => hl.lipschitzOnWith.absolutelyContinuousOnInterval,
    ae_of_all _ (A.proxy_diff t v hr)⟩

end Stage
end
end LSV.Calibration.CIR
