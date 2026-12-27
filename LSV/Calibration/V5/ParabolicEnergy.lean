/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.ParabolicBox

/-!
# Energy identity with a polynomial cutoff on a backward rectangle
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 650000
namespace LSV.Calibration.V5.Parabolic
noncomputable section


variable (U : Flow) {r : ℝ}

def weight (r x : ℝ) := r^2 - x^2

theorem Flow.time_sq (hr : 0 < r) (hr' : r ≤ 1) (x : ℝ) :
    (∫ t in time r, (U.u (t,x)^2 + (t+r)*(2*U.u (t,x)*U.p (t,x)))) =
      r * U.u (0,x)^2 := by
  let w (t : ℝ) := U.u (-r,x) + ∫ s in (-r)..t, U.p (s,x)
  have he (t : ℝ) (ht : t ∈ time r) : w t = U.u (t,x) := by
    unfold w
    rw [← U.dt _ ⟨neg_le_neg hr',by linarith⟩ _ ⟨(neg_le_neg hr').trans ht.1,ht.2⟩ x]
    ring
  have ht : -r ≤ 0 := by linarith
  have hi := U.bp.vertical x (-r) 0
  have h₀ : ContDiff ℝ 1 (fun _ : ℝ => U.u (-r,x)) := contDiff_const
  have hw : AbsolutelyContinuousOnInterval w (-r) 0 :=
    h₀.contDiffOn.absolutelyContinuousOnInterval.add
      (hi.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)
  have hc : ContDiff ℝ 1 (fun t : ℝ => t+r) := by fun_prop
  have hY : AbsolutelyContinuousOnInterval (fun t => (t+r)*(w t*w t)) (-r) 0 :=
    hc.contDiffOn.absolutelyContinuousOnInterval.fun_mul (hw.fun_mul hw)
  have hd : (fun t => U.u (t,x)^2 + (t+r)*(2*U.u (t,x)*U.p (t,x))) =ᵐ[volume.restrict (time r)]
      deriv (fun t => (t+r)*(w t*w t)) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc,ae_restrict_of_ae hi.ae_hasDerivAt_integral]
      with t htt h
    have hu : t ∈ uIcc (-r) 0 := by rwa [uIcc_of_le ht]
    have h₁ : HasDerivAt w (U.p (t,x)) t := (h hu (-r) left_mem_uIcc).const_add _
    rw [(((hasDerivAt_id' t).add_const r).fun_mul (h₁.fun_mul h₁)).deriv,he t htt]
    ring
  rw [integral_congr_ae hd,time,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le ht,
    hY.integral_deriv_eq_sub,he 0 (right_mem_Icc.mpr ht)]
  ring

def cross (r : ℝ) (z : ℝ × ℝ) :=
  weight r z.2 ^ 2 * U.g z + 2 * weight r z.2 * (-2*z.2) * U.u z

theorem Flow.parts (hr : 0 < r) (t : ℝ) :
    (∫ x in space r, weight r x^2 * U.u (t,x) * U.p (t,x)) =
      -(∫ x in space r, cross U r (t,x) * U.v (t,x)) := by
  let w (x : ℝ) := weight r x^2 * U.u (t,x)
  have h₁ (x : ℝ) : HasDerivAt w (cross U r (t,x)) x := by
    have h : HasDerivAt (weight r) (-2*x) x := by
      convert (((hasDerivAt_id' x).pow 2).const_sub (r^2)) using 1
      · rfl
      · norm_num
    convert (h.pow 2).mul (U.dx t x) using 1
    simp only [cross,Pi.pow_apply,Nat.cast_ofNat]
    ring
  have hu : Continuous (fun x => U.u (t,x)) := continuous_iff_continuousAt.mpr fun x =>
    (U.dx t x).continuousAt
  have hg : Continuous (fun x => U.g (t,x)) := U.cg.comp (continuous_const.prodMk continuous_id)
  have hc : Continuous (fun x => cross U r (t,x)) := by unfold cross weight; fun_prop
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (a := -r) (b := r) (u := w) (u' := fun x => cross U r (t,x))
    (fun x _ => h₁ x) (fun x _ => U.dv t x) (hc.intervalIntegrable _ _)
    ((U.cp t).intervalIntegrable _ _)
  have hl : w (-r) = 0 := by simp [w,weight]
  have hrw : w r = 0 := by simp [w,weight]
  rw [hl,hrw,zero_mul,zero_mul,sub_zero,zero_sub] at h
  have he : -r ≤ r := by linarith
  rw [space,integral_Icc_eq_integral_Ioc,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le he,← intervalIntegral.integral_of_le he]
  exact h

theorem Bdd.integrable_weight {f : Field} (hf : Bdd f) {w : Field} (hw : Continuous w)
    (r : ℝ) : IntegrableOn (fun z => w z * f z) (box r) := by
  obtain ⟨M,_,hm⟩ := hf.bound
  refine (((hw.continuousOn.integrableOn_compact (box_compact r)).norm).mul_const M).mono'
    (hw.measurable.mul hf.meas).aestronglyMeasurable (ae_of_all _ fun z => ?_)
  rw [norm_mul, Real.norm_eq_abs (f z)]
  exact mul_le_mul_of_nonneg_left (hm z) (norm_nonneg _)

def balance (r : ℝ) (z : ℝ × ℝ) :=
  weight r z.2 ^ 2 * U.u z ^ 2 - (2*(z.1+r)) * (cross U r z * U.v z)

theorem Flow.integrable_balance (r : ℝ) : IntegrableOn (balance U r) (box r) := by
  let w (z : ℝ × ℝ) := weight r z.2
  have hw : Continuous w := by unfold w weight; fun_prop
  have h₁ := (U.bg.mul U.bv).integrable_weight
    (w := fun z => (2*(z.1+r))*w z^2) (by fun_prop) r
  have h₂ := (U.bu.mul U.bv).integrable_weight
    (w := fun z => (2*(z.1+r))* (2*w z*(-2*z.2))) (by fun_prop) r
  apply ((U.bu.sq.integrable_weight (hw.pow 2) r).sub (h₁.add h₂)).congr
  refine ae_of_all _ fun z => ?_
  simp only [Pi.sub_apply,Pi.add_apply,Pi.pow_apply,balance,cross,w]
  ring

theorem Flow.energy_balance (hr : 0 < r) (hr' : r ≤ 1) :
    0 ≤ ∫ z in box r, balance U r z := by
  let W (z : ℝ × ℝ) := weight r z.2^2
  let G (z : ℝ × ℝ) := W z * U.u z^2 + (2*(z.1+r)*W z) * (U.u z * U.p z)
  have hw : Continuous W := by unfold W weight; fun_prop
  have hi : IntegrableOn G (box r) :=
    (U.bu.sq.integrable_weight hw r).add
      ((U.bu.mul U.bp).integrable_weight (w := fun z => 2*(z.1+r)*W z) (by fun_prop) r)
  have ht : 0 ≤ ∫ z in box r, G z := by
    change 0 ≤ ∫ z in box r, G z ∂(volume.prod volume)
    have hii : IntegrableOn G (time r ×ˢ space r) (volume.prod volume) := hi
    rw [IntegrableOn,← Measure.prod_restrict] at hii
    rw [box,← Measure.prod_restrict,integral_prod_symm G hii]
    apply integral_nonneg
    intro x
    have he : (fun t => G (t,x)) = fun t => weight r x^2 *
        (U.u (t,x)^2 + (t+r)*(2*U.u (t,x)*U.p (t,x))) := by
      funext t
      unfold G W
      ring
    change 0 ≤ ∫ t in time r, G (t,x)
    rw [he,integral_const_mul,U.time_sq hr hr']
    positivity
  refine ht.trans_eq ?_
  erw [setIntegral_prod G hi,setIntegral_prod _ (U.integrable_balance r)]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  have hu : Continuous (fun x => U.u (t,x)) := continuous_iff_continuousAt.mpr fun x =>
    (U.dx t x).continuousAt
  have hg : Continuous (fun x => U.g (t,x)) := U.cg.comp (continuous_const.prodMk continuous_id)
  have hv : Continuous (fun x => U.v (t,x)) := continuous_iff_continuousAt.mpr fun x =>
    (U.dv t x).continuousAt
  have hp := U.cp t
  have hc : Continuous (fun x => cross U r (t,x)) := by unfold cross weight; fun_prop
  have h₀ : Continuous (weight r) := by unfold weight; fun_prop
  have he : (fun x => G (t,x)) = fun x => weight r x^2 * U.u (t,x)^2 +
      (2*(t+r)) * (weight r x^2 * U.u (t,x) * U.p (t,x)) := by
    funext x
    unfold G W
    ring
  have h₁ := ((h₀.pow 2).mul (hu.pow 2)).integrableOn_Icc (μ := volume) (a := -r) (b := r)
  have h₂ := ((((h₀.pow 2).mul hu).mul hp).integrableOn_Icc (μ := volume) (a := -r) (b := r)).const_mul (2*(t+r))
  have h₃ := ((hc.mul hv).integrableOn_Icc (μ := volume) (a := -r) (b := r)).const_mul (2*(t+r))
  change (∫ x in space r, G (t,x)) = ∫ x in space r, balance U r (t,x)
  erw [he,integral_add h₁ h₂,integral_const_mul,U.parts hr t,mul_neg,← sub_eq_add_neg,
    ← integral_const_mul,← integral_sub h₁ h₃]
  rfl

end
end LSV.Calibration.V5.Parabolic
