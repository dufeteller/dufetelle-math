/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.ForcedFourierMode
import Mathlib.MeasureTheory.Function.L2Space

/-! Exact modal energy with the skew drift removed from the time derivative. -/

open MeasureTheory Set intervalIntegral
open scoped InnerProductSpace

namespace DufetelleMath.Analysis

/-- Only the real part of the rate contributes to dissipation. The
first integral is the energy of the time derivative after removal
of the drift phase. The identity includes the zero mode. -/
theorem forcedFourierMode_exact_energy (rate : ℂ) (f : ℝ → ℂ) {T : ℝ}
    (hT : 0 ≤ T) (hf : IntervalIntegrable f volume 0 T)
    (hf₂ : IntervalIntegrable (fun s => ‖f s‖ ^ 2) volume 0 T) :
    let a := -rate.re
    let u := forcedFourierMode rate f
    IntervalIntegrable (fun s => ‖f s - (a : ℂ) * u s‖ ^ 2) volume 0 T ∧
      (∫ s in 0..T, ‖f s - (a : ℂ) * u s‖ ^ 2) +
        a ^ 2 * (∫ s in 0..T, ‖u s‖ ^ 2) + a * ‖u T‖ ^ 2 =
          ∫ s in 0..T, ‖f s‖ ^ 2 := by
  intro a u
  let E (s : ℝ) := ‖u s‖ ^ 2
  let D (s : ℝ) := ‖f s - (a : ℂ) * u s‖ ^ 2
  let Q (s : ℝ) := ‖f s‖ ^ 2
  have hE : AbsolutelyContinuousOnInterval E 0 T := forcedFourierMode_norm_sq_absolutelyContinuous rate f hf
  have iE : IntervalIntegrable E volume 0 T := hE.continuousOn.intervalIntegrable
  have ideriv : IntervalIntegrable (deriv E) volume 0 T := hE.intervalIntegrable_deriv
  have e : ∀ᵐ s ∂volume.restrict (Ioc 0 T), D s + a ^ 2 * E s + a * deriv E s = Q s := by
    filter_upwards [(forcedFourierMode_evolution rate f hT hf).2.2] with s hd
    change ‖f s - (a : ℂ) * u s‖ ^ 2 + a ^ 2 * ‖u s‖ ^ 2 +
      a * deriv (fun s => ‖u s‖ ^ 2) s = ‖f s‖ ^ 2
    rw [hd.norm_sq.deriv]
    let z := u s
    let b := f s
    change ‖b - (a : ℂ) * z‖ ^ 2 + a ^ 2 * ‖z‖ ^ 2 +
      a * (2 * ⟪z, rate * z + b⟫_ℝ) = ‖b‖ ^ 2
    simp only [Complex.inner,Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,
      Complex.sub_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.add_re,
      Complex.add_im,Complex.conj_re,Complex.conj_im]
    dsimp only [a]
    ring
  have ei : D =ᵐ[volume.restrict (uIoc 0 T)] fun s => Q s - (a ^ 2 * E s + a * deriv E s) := by
    rw [uIoc_of_le hT]
    exact e.mono (fun s hs => by linarith only [hs])
  have iD : IntervalIntegrable D volume 0 T :=
    (hf₂.sub ((iE.const_mul (a ^ 2)).add (ideriv.const_mul a))).congr_ae ei.symm
  have i1 := iE.const_mul (a ^ 2)
  have i2 := ideriv.const_mul a
  have hint : (∫ s in 0..T, D s + a ^ 2 * E s + a * deriv E s) = ∫ s in 0..T, Q s := by
    apply intervalIntegral.integral_congr_ae_restrict
    rwa [uIoc_of_le hT]
  rw [intervalIntegral.integral_add (iD.add i1) i2, intervalIntegral.integral_add iD i1,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hE.integral_deriv_eq_sub] at hint
  have h0 : E 0 = 0 := by simp [E,u,forcedFourierMode]
  rw [h0, sub_zero] at hint
  exact ⟨iD,hint⟩

/-- The nonzero damped modes satisfy explicit spatial, trace, and time
derivative estimates. The ratio `b` compares the skew rate to the
dissipative rate, and `w` is the desired spatial weight. -/
theorem forcedFourierMode_weighted_estimates (rate : ℂ) (f : ℝ → ℂ) {T w b : ℝ}
    (hT : 0 ≤ T) (hr : rate.re < 0) (hw : 0 ≤ w)
    (hskew : |rate.im| ≤ b * (-rate.re))
    (hf : IntervalIntegrable f volume 0 T)
    (hf₂ : IntervalIntegrable (fun s => ‖f s‖ ^ 2) volume 0 T) :
    let a := -rate.re
    let u := forcedFourierMode rate f
    let F := ∫ s in 0..T, ‖f s‖ ^ 2
    w ^ 2 * (∫ s in 0..T, ‖u s‖ ^ 2) ≤ (w / a) ^ 2 * F ∧
      w * ‖u T‖ ^ 2 ≤ (w / a) * F ∧
      (∫ s in 0..T, ‖rate * u s + f s‖ ^ 2) ≤ (1 + b ^ 2) * F := by
  intro a u F
  let E (s : ℝ) := ‖u s‖ ^ 2
  let D (s : ℝ) := ‖f s - (a : ℂ) * u s‖ ^ 2
  let W (s : ℝ) := ‖rate * u s + f s‖ ^ 2
  have ha : 0 < a := neg_pos.mpr hr
  have hc := (forcedFourierMode_evolution rate f hT hf).2.1
  have iE : IntervalIntegrable E volume 0 T := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hT]
    exact hc.norm.fun_pow 2
  obtain ⟨iD, he⟩ := forcedFourierMode_exact_energy rate f hT hf hf₂
  change (∫ s in 0..T, D s) + a ^ 2 * (∫ s in 0..T, E s) + a * ‖u T‖ ^ 2 = F at he
  have eA : a ^ 2 * (∫ s in 0..T, E s) ≤ F := by
    linarith only [he, intervalIntegral.integral_nonneg (μ := volume) hT (f := D) (fun _ _ => sq_nonneg _),
      mul_nonneg ha.le (sq_nonneg ‖u T‖)]
  have eB : a * ‖u T‖ ^ 2 ≤ F := by
    linarith only [he, intervalIntegral.integral_nonneg (μ := volume) hT (f := D) (fun _ _ => sq_nonneg _),
      mul_nonneg (sq_nonneg a) (intervalIntegral.integral_nonneg (μ := volume) hT (f := E) (fun _ _ => sq_nonneg _))]
  refine ⟨?_,?_,?_⟩
  · have h := mul_le_mul_of_nonneg_left eA (sq_nonneg (w / a))
    have ea : (w / a) ^ 2 * a ^ 2 = w ^ 2 := by rw [← mul_pow, div_mul_cancel₀ _ ha.ne']
    rwa [← mul_assoc, ea] at h
  · have h := mul_le_mul_of_nonneg_left eB (div_nonneg hw ha.le)
    rwa [← mul_assoc, div_mul_cancel₀ _ ha.ne'] at h
  have r : rate + (a : ℂ) = (rate.im : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [a, Complex.mul_re, Complex.mul_im]
  have hW (s : ℝ) : W s ≤ (1 + b ^ 2) * (D s + a ^ 2 * E s) := by
    let x := ‖f s - (a : ℂ) * u s‖
    let y := a * ‖u s‖
    have est : ‖rate * u s + f s‖ ≤ x + b * y := by
      have eq : rate * u s + f s = (f s - (a : ℂ) * u s) + (rate + (a : ℂ)) * u s := by ring
      rw [eq, r]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
      change x + |rate.im| * ‖u s‖ ≤ x + b * y
      have hbnd : |rate.im| * ‖u s‖ ≤ b * y := by
        dsimp only [y]
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hskew (norm_nonneg _)
      exact add_le_add_right hbnd x
    apply (pow_le_pow_left₀ (norm_nonneg _) est 2).trans
    change (x + b * y) ^ 2 ≤ (1 + b ^ 2) * (x ^ 2 + a ^ 2 * ‖u s‖ ^ 2)
    rw [← mul_pow]
    nlinarith only [sq_nonneg (b * x - y)]
  have iR := (iD.add (iE.const_mul (a ^ 2))).const_mul (1 + b ^ 2)
  have iW : IntervalIntegrable W volume 0 T := by
    apply iR.mono_fun
    · rw [uIoc_of_le hT]
      have hcu : AEStronglyMeasurable (fun s => rate * u s) (volume.restrict (Ioc 0 T)) := by
        rw [restrict_Ioc_eq_restrict_Icc]
        exact (hc.const_mul rate).aestronglyMeasurable measurableSet_Icc
      exact (hcu.add hf.1.aestronglyMeasurable).norm.pow 2
    · exact ae_of_all _ (fun s => by
        change ‖W s‖ ≤ ‖(1 + b ^ 2) * (D s + a ^ 2 * E s)‖
        rw [Real.norm_of_nonneg (show 0 ≤ W s from sq_nonneg _),
          Real.norm_of_nonneg (by dsimp only [D, E]; positivity)]
        exact hW s)
  have est := intervalIntegral.integral_mono_on hT iW iR (fun s _ => hW s)
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add iD (iE.const_mul (a ^ 2)),
    intervalIntegral.integral_const_mul] at est
  refine est.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  linarith only [he, mul_nonneg ha.le (sq_nonneg ‖u T‖)]

/-- The spatially constant mode is the primitive of the source. Its
uniform norm costs at most `sqrt T` and its Bochner norm costs at most `T`. -/
theorem forcedFourierMode_zero_estimates (f : ℝ → ℂ) {T : ℝ}
    (hT : 0 ≤ T) (hf : IntervalIntegrable f volume 0 T)
    (hf₂ : IntervalIntegrable (fun s => ‖f s‖ ^ 2) volume 0 T) :
    let F := ∫ s in 0..T, ‖f s‖ ^ 2
    (∀ t ∈ Icc 0 T, ‖forcedFourierMode 0 f t‖ ^ 2 ≤ T * F) ∧
      (∫ s in 0..T, ‖forcedFourierMode 0 f s‖ ^ 2) ≤ T ^ 2 * F := by
  intro F
  let μ : Measure ℝ := volume.restrict (Ioc 0 T)
  have f2 : MemLp f 2 μ := (memLp_two_iff_integrable_sq_norm hf.1.aestronglyMeasurable).2 hf₂.1
  have g2 : MemLp (fun _ : ℝ => (1 : ℂ)) 2 μ := memLp_const _
  have hmass : μ.real univ = T := by simp [μ,MeasureTheory.measureReal_def, Real.volume_Ioc, hT]
  have hF : ∫ s, ‖f s‖ ^ (2 : ℝ) ∂μ = F := by
    simpa only [Real.rpow_two] using
      (intervalIntegral.integral_of_le (f := fun s => ‖f s‖ ^ (2 : ℕ)) hT).symm
  have fH := integral_mul_norm_le_Lp_mul_Lq (μ := μ) Real.HolderConjugate.two_two
    (by simpa only [ENNReal.ofReal_ofNat] using f2) (by simpa only [ENNReal.ofReal_ofNat] using g2)
  have hC : (∫ s, ‖f s‖ ∂μ) ≤ Real.sqrt F * Real.sqrt T := by
    simpa only [norm_one, mul_one, Real.one_rpow, MeasureTheory.integral_const, smul_eq_mul, mul_one, hmass, hF,
      one_div, Real.sqrt_eq_rpow] using fH
  have hF0 : 0 ≤ F := intervalIntegral.integral_nonneg hT fun _ _ => sq_nonneg _
  have trace (t : ℝ) (ht : t ∈ Icc 0 T) : ‖forcedFourierMode 0 f t‖ ^ 2 ≤ T * F := by
    have H : ‖forcedFourierMode 0 f t‖ ≤ Real.sqrt F * Real.sqrt T := by
      calc
        ‖forcedFourierMode 0 f t‖ = ‖∫ s in 0..t, f s‖ := by simp [forcedFourierMode]
        _ ≤ ∫ s in 0..t, ‖f s‖ := norm_integral_le_integral_norm ht.1
        _ ≤ ∫ s in 0..T, ‖f s‖ :=
          integral_mono_interval le_rfl ht.1 ht.2 (ae_of_all _ fun _ => norm_nonneg _) hf.norm
        _ ≤ Real.sqrt F * Real.sqrt T := by rwa [integral_of_le hT]
    have h := pow_le_pow_left₀ (norm_nonneg _) H 2
    simpa only [mul_pow, Real.sq_sqrt hF0, Real.sq_sqrt hT, mul_comm F T] using h
  refine ⟨trace, ?_⟩
  have iU : IntervalIntegrable (fun t => ‖forcedFourierMode 0 f t‖ ^ 2) volume 0 T :=
    (forcedFourierMode_norm_sq_absolutelyContinuous 0 f hf).continuousOn.intervalIntegrable
  have H := integral_mono_on hT iU (intervalIntegrable_const (c := T * F)) trace
  simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, ← mul_assoc, ← pow_two] using H

end DufetelleMath.Analysis
