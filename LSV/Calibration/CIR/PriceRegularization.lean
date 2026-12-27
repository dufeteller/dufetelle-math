/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.PriceAverage

/-!
# A concrete family of admissible quadratic targets with uniform price error
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5.Parabolic (Field)
open LSV.Interval (SectionDerivative)
namespace Regularization
variable {a : Field} {T r x y t : ℝ} (H : V5.Elliptic a T)


def quotient (a : Field) (r t x : ℝ) := (a (t,x+r)-a (t,x))/r

include H

theorem derivative (hr : 0 < r) (ht : t ∈ Icc 0 T) (x : ℝ) :
    HasDerivAt (fun x => average a r (t,x)) (quotient a r t x) x := by
  let f (s : ℝ) := a (t,s)
  let F (u : ℝ) := ∫ s in (0:ℝ)..u, f s
  have hc : Continuous f := (H.lip t ht).continuous
  have hd (u : ℝ) : HasDerivAt F (f u) u :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have he : (fun x => average a r (t,x)) = fun x => (F (x+r)-F x)/r := by
    funext y
    change (∫ s in Ioc (0:ℝ) r, f (y+s))/r = _
    rw [← intervalIntegral.integral_of_le hr.le,intervalIntegral.integral_comp_add_left,add_zero]
    have hh := intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (μ := volume) 0 y) (hc.intervalIntegrable y (y+r))
    unfold F
    rw [← hh,add_sub_cancel_left]
  rw [he]
  have hu : HasDerivAt (fun y => F (y+r)) (f (x+r)) x := by
    simpa only [Function.comp_def,mul_one] using!
      (hd (x+r)).comp x ((hasDerivAt_id' x).add_const r)
  exact (hu.sub (hd x)).div_const r

theorem quotient_lip (hr : 0 < r) (ht : t ∈ Icc 0 T) :
    LipschitzWith ⟨(H.K+H.K : ℝ)/r,by positivity⟩ (quotient a r t) := by
  have hi : LipschitzWith H.K (fun x => a (t,x+r)) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa only [dist_add_right] using (H.lip t ht).dist_le_mul (x+r) (y+r)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have hh := (hi.sub (H.lip t ht)).dist_le_mul x y
  change dist (quotient a r t x) (quotient a r t y) ≤ ((H.K+H.K : ℝ)/r)*dist x y
  simp only [quotient,dist_eq_norm,← sub_div,norm_div,Real.norm_of_nonneg hr.le,
    NNReal.coe_add] at hh ⊢
  exact (div_le_div_of_nonneg_right hh hr.le).trans_eq (by ring)

theorem second (hr : 0 < r) : Fisher.SpatialSecond T (average a r) := by
  refine ⟨(H.K+H.K : ℝ)/r,by positivity,?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have hu := Ioc_subset_Icc_self ht
  have hl := lip H hr hu
  have hd := quotient_lip H hr hu
  refine ⟨quotient a r t,deriv (quotient a r t),⟨_,EventuallyEq.rfl,
    fun _ _ _ _ => hl.lipschitzOnWith.absolutelyContinuousOnInterval,
    ae_of_all _ (derivative H hr hu)⟩,⟨_,EventuallyEq.rfl,
    fun _ _ _ _ => hd.lipschitzOnWith.absolutelyContinuousOnInterval,?_⟩,
    ae_of_all _ fun _ => norm_deriv_le_of_lipschitz hd⟩
  rw [Measure.restrict_univ]
  exact hd.ae_differentiableAt_real.mono fun _ hx => hx.hasDerivAt

def elliptic (hr : 0 < r) : V5.Elliptic (average a r) T :=
  ⟨H.lo,H.hi,H.K,H.positive,measurable H.measurable r,fun _ => bounds H hr,fun _ => lip H hr⟩

theorem same (hr : 0 < r) : H.SameBounds (elliptic H hr) := ⟨rfl,rfl,rfl⟩

theorem converges (ht : t ∈ Icc 0 T) (x : ℝ) :
    Tendsto (fun n => average a (Flux.radius n) (t,x)) atTop (𝓝 (a (t,x))) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ => norm_nonneg _)
    (fun n => error H (Flux.radius_pos n) ht x)
    (by simpa only [mul_zero] using Flux.radius_limit.const_mul (H.K:ℝ))

end Regularization

end
end LSV.Calibration.CIR
