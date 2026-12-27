/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! The zero-trace Duhamel solution for one forced Fourier mode. -/

open MeasureTheory Set intervalIntegral
open scoped InnerProductSpace

namespace DufetelleMath.Analysis

/-- Zero-trace solution of one complex mode with a locally integrable source.
The real part of the exponent may vanish, so the zero mode uses the same formula. -/
noncomputable def forcedFourierMode (rate : ℂ) (f : ℝ → ℂ) (t : ℝ) : ℂ :=
  ∫ s in 0..t, Complex.exp (rate * ((t : ℂ) - (s : ℂ))) * f s

private theorem forcedFourierMode_eq_primitive (rate : ℂ) (f : ℝ → ℂ) (t : ℝ) :
    forcedFourierMode rate f t = Complex.exp (rate * (t : ℂ)) *
      ∫ s in 0..t, Complex.exp (-rate * (s : ℂ)) * f s := by
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro s _
  change Complex.exp (rate * ((t : ℂ) - (s : ℂ))) * f s =
    Complex.exp (rate * (t : ℂ)) * (Complex.exp (-rate * (s : ℂ)) * f s)
  have he : rate * ((t : ℂ) - (s : ℂ)) = rate * (t : ℂ) + (-rate) * (s : ℂ) := by ring
  rw [he, Complex.exp_add, mul_assoc]

/-- The Duhamel convolution has the prescribed trace and solves the mode
equation almost everywhere for an interval-integrable source. -/
theorem forcedFourierMode_evolution (rate : ℂ) (f : ℝ → ℂ) {T : ℝ} (hT : 0 ≤ T)
    (hf : IntervalIntegrable f volume 0 T) :
    forcedFourierMode rate f 0 = 0 ∧ ContinuousOn (forcedFourierMode rate f) (Icc 0 T) ∧
      ∀ᵐ t ∂volume.restrict (Ioc 0 T),
        HasDerivAt (forcedFourierMode rate f) (rate * forcedFourierMode rate f t + f t) t := by
  let e (t : ℝ) := Complex.exp (rate * (t : ℂ))
  let g (t : ℝ) := Complex.exp (-rate * (t : ℂ)) * f t
  let G (t : ℝ) := ∫ s in 0..t, g s
  have he : Continuous e := Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  have hg : IntervalIntegrable g volume 0 T :=
    hf.continuousOn_mul ((Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)).continuousOn)
  have hG : ContinuousOn G (Icc 0 T) := by
    simpa only [uIcc_of_le hT] using continuousOn_primitive_interval' hg left_mem_uIcc
  have eq (t : ℝ) : forcedFourierMode rate f t = e t * G t :=
    forcedFourierMode_eq_primitive rate f t
  refine ⟨by simp [forcedFourierMode], (he.continuousOn.mul hG).congr (fun t _ => eq t), ?_⟩
  filter_upwards [ae_restrict_of_ae (s := Ioc 0 T) hg.ae_hasDerivAt_integral,
    ae_restrict_mem measurableSet_Ioc] with t ht ht'
  have hu : t ∈ uIcc 0 T := by rw [uIcc_of_le hT]; exact ⟨ht'.1.le, ht'.2⟩
  have hdt : HasDerivAt G (g t) t := ht hu 0 left_mem_uIcc
  have hcoe : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 t := by
    simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one] using!
      (Complex.ofRealCLM.hasDerivAt (x := t))
  have hge : HasDerivAt e (e t * rate) t := by
    simpa only [mul_one] using (hcoe.const_mul rate).cexp
  have hr := hge.mul hdt
  have heq : e t * g t = f t := by
    change Complex.exp (rate * (t : ℂ)) * (Complex.exp (-rate * (t : ℂ)) * f t) = f t
    rw [← mul_assoc, ← Complex.exp_add, neg_mul, add_neg_cancel, Complex.exp_zero, one_mul]
  have hv : e t * rate * G t + e t * g t = rate * forcedFourierMode rate f t + f t := by
    rw [heq, eq]
    ring
  rw [← hv]
  exact hr.congr_of_eventuallyEq (Filter.Eventually.of_forall eq)

private theorem forcedFourierMode_coordinates_absolutelyContinuous (rate : ℂ) (f : ℝ → ℂ) {T : ℝ}
    (hf : IntervalIntegrable f volume 0 T) :
    AbsolutelyContinuousOnInterval (fun s => (forcedFourierMode rate f s).re) 0 T ∧
      AbsolutelyContinuousOnInterval (fun s => (forcedFourierMode rate f s).im) 0 T := by
  let e (s : ℝ) := Complex.exp (rate * (s : ℂ))
  let g (s : ℝ) := Complex.exp (-rate * (s : ℂ)) * f s
  let G (s : ℝ) := ∫ q in 0..s, g q
  have se : ContDiff ℝ 1 e := Complex.contDiff_exp.comp
    (contDiff_const.mul Complex.ofRealCLM.contDiff)
  have hg : IntervalIntegrable g volume 0 T :=
    hf.continuousOn_mul ((Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)).continuousOn)
  have hG (L : ℂ →L[ℝ] ℝ) : AbsolutelyContinuousOnInterval (fun s => L (G s)) 0 T := by
    have hi : IntervalIntegrable (fun s => L (g s)) volume 0 T :=
      ⟨L.integrable_comp hg.1, L.integrable_comp hg.2⟩
    refine (hi.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc).congr ?_
    intro s hs
    exact L.intervalIntegral_comp_comm (hg.mono_set (uIcc_subset_uIcc_left hs))
  have red : AbsolutelyContinuousOnInterval (fun s => (e s).re) 0 T :=
    (Complex.reCLM.contDiff.comp se).contDiffOn.absolutelyContinuousOnInterval
  have imd : AbsolutelyContinuousOnInterval (fun s => (e s).im) 0 T :=
    (Complex.imCLM.contDiff.comp se).contDiffOn.absolutelyContinuousOnInterval
  have ar : AbsolutelyContinuousOnInterval (fun s => (e s * G s).re) 0 T := by
    refine ((red.fun_mul (hG Complex.reCLM)).sub (imd.fun_mul (hG Complex.imCLM))).congr ?_
    intro s _
    rfl
  have ai : AbsolutelyContinuousOnInterval (fun s => (e s * G s).im) 0 T := by
    refine ((red.fun_mul (hG Complex.imCLM)).add (imd.fun_mul (hG Complex.reCLM))).congr ?_
    intro s _
    rfl
  exact ⟨ar.congr (fun s _ => congrArg Complex.re (forcedFourierMode_eq_primitive rate f s).symm),
    ai.congr (fun s _ => congrArg Complex.im (forcedFourierMode_eq_primitive rate f s).symm)⟩

/-- The squared amplitude of a Duhamel mode is absolutely continuous even
when the forcing is only integrable. -/
theorem forcedFourierMode_norm_sq_absolutelyContinuous (rate : ℂ) (f : ℝ → ℂ) {T : ℝ}
    (hf : IntervalIntegrable f volume 0 T) :
    AbsolutelyContinuousOnInterval (fun s => ‖forcedFourierMode rate f s‖ ^ 2) 0 T := by
  obtain ⟨ar,ai⟩ := forcedFourierMode_coordinates_absolutelyContinuous rate f hf
  exact ((ar.fun_mul ar).add (ai.fun_mul ai)).congr
    (fun s _ => Complex.normSq_eq_norm_sq (forcedFourierMode rate f s))

/-- Integral form of the forced mode equation from the original zero trace,
valid at each time in the interval for a merely integrable source. -/
theorem forcedFourierMode_integral_evolution (rate : ℂ) (f : ℝ → ℂ) {T : ℝ}
    (hT : 0 ≤ T) (hf : IntervalIntegrable f volume 0 T) :
    ∀ t ∈ Icc 0 T,
      forcedFourierMode rate f t = ∫ s in 0..t, rate * forcedFourierMode rate f s + f s := by
  intro t ht
  let u := forcedFourierMode rate f
  let F (s : ℝ) := rate * u s + f s
  have hsub : uIcc (0 : ℝ) t ⊆ uIcc 0 T := by
    rw [uIcc_of_le ht.1, uIcc_of_le hT]
    exact Icc_subset_Icc_right ht.2
  have hf' := hf.mono_set hsub
  obtain ⟨hzero,hc,he⟩ := forcedFourierMode_evolution rate f ht.1 hf'
  have iF : IntervalIntegrable F volume 0 t := by
    have iu : IntervalIntegrable u volume 0 t := by
      refine ContinuousOn.intervalIntegrable (μ := volume) ?_
      rw [uIcc_of_le ht.1]
      exact hc
    exact (iu.const_mul _).add hf'
  obtain ⟨ar,ai⟩ := forcedFourierMode_coordinates_absolutelyContinuous rate f hf'
  have coord (L : ℂ →L[ℝ] ℝ) (ac : AbsolutelyContinuousOnInterval (fun s => L (u s)) 0 t) :
      L (u t) = L (∫ s in 0..t, F s) := by
    calc
      L (u t) = L (u t) - L (u 0) := by rw [show u 0 = 0 from hzero, map_zero, sub_zero]
      _ = ∫ s in 0..t, deriv (fun v => L (u v)) s := ac.integral_deriv_eq_sub.symm
      _ = ∫ s in 0..t, L (F s) := by
        apply intervalIntegral.integral_congr_ae_restrict
        rw [uIoc_of_le ht.1]
        filter_upwards [he] with s hd
        exact (L.hasFDerivAt.comp_hasDerivAt s hd).deriv
      _ = _ := L.intervalIntegral_comp_comm iF
  exact Complex.ext (coord Complex.reCLM ar) (coord Complex.imCLM ai)

private theorem deriv_mode_norm_sq_le {u : ℝ → ℂ} {t : ℝ} {rate f : ℂ}
    (hr : rate.re < 0) (h : HasDerivAt u (rate * u t + f) t) :
    deriv (fun s => ‖u s‖ ^ 2) t + (-rate.re) * ‖u t‖ ^ 2 ≤ ‖f‖ ^ 2 / (-rate.re) := by
  let z := u t
  rw [h.norm_sq.deriv]
  change 2 * ⟪z, rate * z + f⟫_ℝ + (-rate.re) * ‖z‖ ^ 2 ≤ ‖f‖ ^ 2 / (-rate.re)
  apply (le_div_iff₀ (neg_pos.mpr hr)).mpr
  simp only [Complex.inner,
    Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  nlinarith only [sq_nonneg ((-rate.re) * z.re - f.re), sq_nonneg ((-rate.re) * z.im - f.im)]

/-- The damping of a zero-trace Fourier mode controls both its final
amplitude and the integral of its squared amplitude for square-integrable forcing. -/
theorem damped_forcedFourierMode_energy (rate : ℂ) (f : ℝ → ℂ) {T : ℝ}
    (hT : 0 ≤ T) (hr : rate.re < 0) (hf : IntervalIntegrable f volume 0 T)
    (hf₂ : IntervalIntegrable (fun s => ‖f s‖ ^ 2) volume 0 T) :
    ‖forcedFourierMode rate f T‖ ^ 2 + (-rate.re) *
      (∫ s in 0..T, ‖forcedFourierMode rate f s‖ ^ 2) ≤
      (-rate.re)⁻¹ * ∫ s in 0..T, ‖f s‖ ^ 2 := by
  let E (s : ℝ) := ‖forcedFourierMode rate f s‖ ^ 2
  let a := -rate.re
  have hE : AbsolutelyContinuousOnInterval E 0 T :=
    forcedFourierMode_norm_sq_absolutelyContinuous rate f hf
  have iE : IntervalIntegrable E volume 0 T := hE.continuousOn.intervalIntegrable
  have comp : ∀ᵐ s ∂volume.restrict (Icc 0 T), deriv E s + a * E s ≤ a⁻¹ * ‖f s‖ ^ 2 := by
    rw [← restrict_Ioc_eq_restrict_Icc]
    filter_upwards [(forcedFourierMode_evolution rate f hT hf).2.2] with s hd
    exact (deriv_mode_norm_sq_le hr hd).trans_eq (by rw [div_eq_mul_inv, mul_comm])
  have H := intervalIntegral.integral_mono_ae_restrict hT
    (hE.intervalIntegrable_deriv.add (iE.const_mul a)) (hf₂.const_mul a⁻¹) comp
  rw [intervalIntegral.integral_add hE.intervalIntegrable_deriv (iE.const_mul a),
    hE.integral_deriv_eq_sub, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at H
  have e₀ : E 0 = 0 := by
    dsimp only [E]
    rw [(forcedFourierMode_evolution rate f hT hf).1, norm_zero, zero_pow (by decide : 2 ≠ 0)]
  rwa [e₀, sub_zero] at H

end DufetelleMath.Analysis
