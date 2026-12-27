/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.Overlap
import LSV.Calibration.CIR.OverlapCost

/-!
# From the conditional translation estimate to the price translation of the full density
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 200000
namespace LSV.Calibration.CIR
noncomputable section

open V5 (tests penalty penalty_pos)
variable {D : Market} {P : Parameters} {μ : ProbabilityMeasure (ℝ × ℝ)}
  {φ : ℕ → smoothCompactTests}

namespace Sequence
variable (F : Sequence D P μ φ)

open LSV.Interval (Cylinder Model)


theorem price_gap_point {R : ℝ} (hR : 0 < R) (n : ℕ) (d : ℝ) (t : D.Time) (x : ℝ) :
    (∫ y, |F.planeDensity n t ((x,y)+(d,0)) - F.planeDensity n t (x,y)|) ≤
      F.q.q (t,x+d)+F.q.q (t,x)-2*F.overlap R d (t,x) +
        R*(Ioc (-R) R).indicator (fun z => F.shift n d (t,z)) x := by
  obtain ⟨hc,hp,hq,hb⟩ := F.overlap_bounds hR d t x
  let S (x) := (F.A n).slice (F.input n t x)
  simp only [Prod.mk_add_mk,add_zero,F.planeDensity_eq]
  refine ((S x).common_cost (S (x+d)) hc hp hq).trans (add_le_add le_rfl ?_)
  refine (mul_le_mul_of_nonneg_right hb (Slice.distance_nonneg _ _)).trans_eq ?_
  by_cases hx : x ∈ Ioc (-R) R
  · rw [indicator_of_mem hx,indicator_of_mem hx]; rfl
  · rw [indicator_of_notMem hx,indicator_of_notMem hx,zero_mul,mul_zero]

theorem price_gap {R : ℝ} (hR : 0 < R) (n : ℕ) (d : ℝ) (t : D.Time) :
    F.gap n (d,0) t ≤ 2-2*F.common R d t + R*F.window n R d t := by
  have hp := F.planeDensity_integrable n t
  have hi : Integrable (fun z => |F.planeDensity n t (z+(d,0)) - F.planeDensity n t z|)
      ((volume : Measure ℝ).prod volume) := ((global_spatial_translation_integrable _ hp (d,0)).1.sub hp).abs
  let f (x : ℝ) := F.q.q (t,x)
  have hq : Integrable f volume := F.q.integrable _ t.2
  have hm := measurePreserving_add_right (volume : Measure ℝ) d
  have he := (Homeomorph.addRight d).isClosedEmbedding.measurableEmbedding
  have hj : Integrable (fun x => f (x+d)) volume := (hm.integrable_comp_emb he).mpr hq
  have ha : (∫ x, f (x+d)) = ∫ x, f x := hm.integral_comp he f
  have hb : (∫ x, f x) = 1 := F.q.mass _ t.2
  have hc := (F.overlap_integrable hR d t).const_mul 2
  have hw : Integrable ((Ioc (-R) R).indicator (fun x => F.shift n d (t,x))) volume :=
    (integrable_indicator_iff measurableSet_Ioc).mpr
      ((F.A n).shiftDistance_integrable (D.temp F.m t) (F.dual n t) d (-R) R)
  refine (integral_prod _ hi).trans_le ?_
  refine (integral_mono hi.integral_prod_left (((hj.fun_add hq).sub hc).fun_add (hw.const_mul R))
    (F.price_gap_point hR n d t)).trans_eq ?_
  rw [integral_add ((hj.fun_add hq).sub hc) (hw.const_mul _)]
  simp only [Pi.sub_apply]
  rw [integral_sub (hj.fun_add hq) hc,
    integral_add hj hq,ha,hb,integral_const_mul,integral_const_mul,
    integral_indicator measurableSet_Ioc,F.window_eq,show (1:ℝ)+1=2 by norm_num]
  rfl

end Sequence

end
end LSV.Calibration.CIR
