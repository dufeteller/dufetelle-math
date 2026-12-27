/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.ScoreTests

/-!
# Distributional estimate before opening the periodic cells

The test need only vanish at the two endpoints of the centered cell.
The score estimate is on the original cell with its probability law.
-/

open MeasureTheory Set Real Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

variable {d : SmoothPeriodicScalarInput} (g : ClassicalPeriodicScalarDensity d)
  {t : ℝ} (ht : t ∈ Icc 0 d.T) (f : lineTests)

theorem score_test_identity (hl : f.val (0-d.L/2) = 0) (hr : f.val (d.L-d.L/2) = 0) :
    (∫ x, LineTest.diff f x ∂(g.centeredLaw t ht : Measure ℝ)) =
      -(∫ x, g.score (t,x) * f.val (x-d.L/2) ∂(g.rectangleLaw t ht : Measure ℝ)) := by
  let v (x : ℝ) := f.val (x-d.L/2)
  let dv (x : ℝ) := LineTest.diff f (x-d.L/2)
  have hv (x : ℝ) : HasDerivAt v (dv x) x :=
    (f.property.1.differentiable (by simp) _).hasDerivAt.comp_sub_const _
  have hc : Continuous (fun x => g.jet 1 (t,x)) :=
    (g.continuous 1).comp (continuous_const.prodMk continuous_id)
  have hd : Continuous dv := (LineTest.continuous_diff f).comp (continuous_id.sub continuous_const)
  have hh := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (a := 0) (b := d.L) (u := fun x => g.jet 0 (t,x)) (u' := fun x => g.jet 1 (t,x))
    (fun x _ => g.spatial 0 t x) (fun x _ => hv x) (hc.intervalIntegrable _ _)
    (hd.intervalIntegrable _ _)
  have h₀ : v 0 = 0 := hl
  have hL : v d.L = 0 := hr
  rw [h₀,hL,mul_zero,mul_zero,sub_zero,zero_sub] at hh
  rw [g.centeredLaw_integral _ _ _ (LineTest.continuous_diff f).stronglyMeasurable,
    g.rectangleLaw_integral,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le d.hL.le]
  refine hh.trans (congrArg Neg.neg ?_)
  rw [intervalIntegral.integral_of_le d.hL.le,integral_Icc_eq_integral_Ioc]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  change g.jet 1 (t,x) * f.val (x-d.L/2) =
    g.jet 0 (t,x) * (g.jet 1 (t,x) / g.jet 0 (t,x) * f.val (x-d.L/2))
  rw [← mul_assoc,mul_div_cancel₀ _ (g.positive t ht x).ne']

theorem score_test_bound (hl : f.val (0-d.L/2) = 0) (hr : f.val (d.L-d.L/2) = 0)
    {r s E : ℝ} (hrs : r.HolderConjugate s)
    (he : (∫ x in Icc 0 d.L, g.jet 0 (t,x) * |g.score (t,x)|^r) ≤ E) :
    |∫ x, LineTest.diff f x ∂(g.centeredLaw t ht : Measure ℝ)| ≤
      E^(1/r) * (∫ x, |f.val x|^s ∂(g.centeredLaw t ht : Measure ℝ))^(1/s) := by
  let m := (g.rectangleLaw t ht : Measure ℝ)
  let v (x : ℝ) := f.val (x-d.L/2)
  let a (x : ℝ) := g.score (t,x)
  have hc : Continuous a :=
    ((g.continuous 1).comp (continuous_const.prodMk continuous_id)).div
      ((g.continuous 0).comp (continuous_const.prodMk continuous_id))
      (fun x => (g.positive t ht x).ne')
  have ha : MemLp a (ENNReal.ofReal r) m := by
    obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hc.continuousOn (s := Icc 0 d.L))
    exact MemLp.of_bound hc.aestronglyMeasurable C
      ((withDensity_absolutelyContinuous _ _).ae_le
        ((ae_restrict_mem measurableSet_Icc).mono fun x hx => hC x hx))
  obtain ⟨K,_,hK⟩ := LineTest.bound f
  have hv : MemLp v (ENNReal.ofReal s) m := MemLp.of_bound
    ((LineTest.continuous f).comp (continuous_id.sub continuous_const)).aestronglyMeasurable K
    (ae_of_all _ fun x => hK _)
  have hh : (∫ x, |a x|^r ∂m) ≤ E := by
    rw [g.rectangleLaw_integral]
    exact he
  have hw : (∫ x, |f.val x|^s ∂(g.centeredLaw t ht : Measure ℝ)) =
      ∫ x, |v x|^s ∂m := by
    rw [g.centeredLaw_integral t ht (fun x => |f.val x|^s)
      (LineTest.power f hrs.symm.pos).continuous.stronglyMeasurable,g.rectangleLaw_integral]
  rw [score_test_identity g ht f hl hr,abs_neg,hw]
  have h := integral_mul_norm_le_Lp_mul_Lq hrs ha hv
  simp only [Real.norm_eq_abs] at h
  refine le_trans ?_ (h.trans (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow (integral_nonneg (fun _ => Real.rpow_nonneg (abs_nonneg _) _))
      hh (one_div_nonneg.mpr hrs.nonneg))
    (Real.rpow_nonneg (integral_nonneg (fun _ => Real.rpow_nonneg (abs_nonneg _) _)) _)))
  simpa only [Real.norm_eq_abs,abs_mul] using
    (norm_integral_le_integral_norm (μ := m) (fun x => a x * v x))

end
end LSV.Interval
