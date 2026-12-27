/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Classical.OriginalSourceDerivativeGrowth
import LSV.StrongExistence.ConditionalMomentSections
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-! Local coefficient bounds for the one-dimensional factor in Proposition 15.5. -/

open MeasureTheory Set Filter
open scoped ENNReal

set_option autoImplicit false

namespace LSV.OriginalLSVCoefficientValues

/-- On each factor cylinder, the original drift and weak spatial derivative
of the diffusion are in (L^4_t L^4_y), and the original diffusion has a
positive uniform lower bound. Equal exponents identify the mixed norm
with the norm for the product measure. -/
theorem real_factor_zhang_local_bounds (d : OriginalLSVCoefficientValues)
    (h : d.ClassicalSourceDerivatives) (R : ℝ) (hR : 0 ≤ R) :
    let ν := (volume.restrict (Icc 0 d.T)).prod (volume.restrict (Icc (-R) R))
    MemLp d.b 4 ν ∧ MemLp h.etaY 4 ν ∧
      ∃ c : ℝ, 0 < c ∧ ∀ t ∈ Icc 0 d.T, ∀ y ∈ Icc (-R) R, c ≤ d.eta (t,y) := by
  intro ν
  let J := Icc (0 : ℝ) d.T ×ˢ Icc (-R) R
  have heq : ν = volume.restrict J := Measure.prod_restrict _ _
  have hJ : MeasurableSet J := measurableSet_Icc.prod measurableSet_Icc
  have hmem : ∀ᵐ w ∂ν, w ∈ J := heq ▸ ae_restrict_mem hJ
  have he (y : ℝ) (hy : y ∈ Icc (-R) R) : Real.exp (y^2) ≤ Real.exp (R^2) := by
    have H := pow_le_pow_left₀ (abs_nonneg y) (abs_le.mpr hy) 2
    exact Real.exp_le_exp.mpr (by simpa only [sq_abs] using H)
  obtain ⟨Cb, hCb, hb⟩ := d.b_growth 1 zero_lt_one
  obtain ⟨Cη, hCη, hη⟩ := h.etaY_growth 1 zero_lt_one
  obtain ⟨Ci, hCi, hi⟩ := d.eta_inverse_growth 1 zero_lt_one
  have hη' : ∀ᵐ w ∂ν, |h.etaY w| ≤ Cη * Real.exp (1 * w.2^2) := by
    rw [heq]
    exact ae_restrict_of_ae_restrict_of_subset (fun _ hw => hw.1) hη
  refine ⟨MemLp.of_bound d.b_measurable.aestronglyMeasurable (Cb * Real.exp (R^2)) ?_,
    MemLp.of_bound h.etaY_measurable.aestronglyMeasurable (Cη * Real.exp (R^2)) ?_, ?_⟩
  · filter_upwards [hmem] with w hw
    rw [Real.norm_eq_abs]
    exact (by simpa only [one_mul] using hb w.1 hw.1 w.2 :
      |d.b w| ≤ Cb * Real.exp (w.2^2)).trans (mul_le_mul_of_nonneg_left (he w.2 hw.2) hCb)
  · filter_upwards [hmem, hη'] with w hw hη
    rw [Real.norm_eq_abs]
    rw [one_mul] at hη
    exact hη.trans (mul_le_mul_of_nonneg_left (he w.2 hw.2) hCη)
  · let c := (1 + Ci * Real.exp (R^2))⁻¹
    have hc : 0 < 1 + Ci * Real.exp (R^2) := by positivity
    refine ⟨c, inv_pos.mpr hc, fun t ht y hy => ?_⟩
    have hη₀ := (d.eta_bounds t ht y).1
    have h₁ := hi t ht y
    rw [abs_of_pos (inv_pos.mpr hη₀), one_mul] at h₁
    have h₂ : (d.eta (t,y))⁻¹ ≤ 1 + Ci * Real.exp (R^2) :=
      (h₁.trans (mul_le_mul_of_nonneg_left (he y hy) hCi)).trans (le_add_of_nonneg_left zero_le_one)
    dsimp [c]
    simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr hη₀) h₂

/-- The spatial sections of the original diffusion admit a jointly
measurable representative which is uniformly Lipschitz and elliptic on
each compact factor interval for almost every time. -/
theorem real_factor_diffusion_has_local_lipschitz_representative
    (d : OriginalLSVCoefficientValues) (h : d.ClassicalSourceDerivatives) :
    ∃ η : ℝ × ℝ → ℝ, Measurable η ∧
      ∀ R : ℝ, 0 < R → ∃ L c : ℝ, 0 ≤ L ∧ 0 < c ∧
        ∀ᵐ t ∂volume.restrict (Icc 0 d.T),
          (fun y => d.eta (t,y)) =ᵐ[volume] (fun y => η (t,y)) ∧
          (∀ y ∈ Icc (-R) R, c ≤ η (t,y) ∧ η (t,y) ≤ d.etaMax) ∧
          ∀ x ∈ Icc (-R) R, ∀ y ∈ Icc (-R) R, |η (t,x) - η (t,y)| ≤ L * |x - y| := by
  obtain ⟨η, hm, hη⟩ := exists_measurable_weak_moment_representative
    d.eta h.etaY d.eta_measurable h.etaY_measurable
  refine ⟨η, hm, fun R hR => ?_⟩
  let J := Icc (-R) R
  let ν := volume.restrict (Icc 0 d.T)
  let μ := volume.restrict J
  obtain ⟨Cb, hCb, hb⟩ := h.etaY_growth 1 zero_lt_one
  obtain ⟨-, -, c, hc, hlow⟩ := d.real_factor_zhang_local_bounds h R hR.le
  let L := Cb * Real.exp (R^2)
  have hL : 0 ≤ L := mul_nonneg hCb (Real.exp_pos _).le
  have heq : ν.prod μ = volume.restrict (Icc 0 d.T ×ˢ J) := Measure.prod_restrict _ _
  have hb' : ∀ᵐ w : ℝ × ℝ ∂ν.prod μ, |h.etaY w| ≤ Cb * Real.exp (1 * w.2^2) := by
    rw [heq]
    exact ae_restrict_of_ae_restrict_of_subset (fun _ hw => hw.1) hb
  refine ⟨L, c, hL, hc, ?_⟩
  filter_upwards [h.etaY_weak, Measure.ae_ae_of_ae_prod hb', ae_restrict_mem measurableSet_Icc]
    with t ht hbound htime
  obtain ⟨he, hAC, hderiv⟩ := hη t ht
  have hnonempty : -R < R := by linarith
  have hηcont : ContinuousOn (fun y => η (t,y)) J := by
    simpa only [J, uIcc_of_le hnonempty.le] using (hAC (-R) R).continuousOn
  have hlow_ae : ∀ᵐ y ∂μ, η (t,y) = max (η (t,y)) c := by
    filter_upwards [ae_restrict_of_ae he, ae_restrict_mem (measurableSet_Icc : MeasurableSet J)]
      with y hy hyJ
    exact (max_eq_left (hy ▸ hlow t htime y hyJ)).symm
  have hup_ae : ∀ᵐ y ∂μ, η (t,y) = min (η (t,y)) d.etaMax := by
    filter_upwards [ae_restrict_of_ae he] with y hy
    exact (min_eq_left (hy ▸ (d.eta_bounds t htime y).2)).symm
  have hlo := Measure.eqOn_Icc_of_ae_eq volume hnonempty.ne hlow_ae hηcont
    ((continuous_id.max continuous_const).comp_continuousOn hηcont)
  have hup := Measure.eqOn_Icc_of_ae_eq volume hnonempty.ne hup_ae hηcont
    ((continuous_id.min continuous_const).comp_continuousOn hηcont)
  refine ⟨he, ?_, ?_⟩
  · intro y hy
    refine ⟨?_, ?_⟩
    · have h' : η (t,y) = max (η (t,y)) c := hlo hy
      exact h'.symm ▸ le_max_right _ _
    · have h' : η (t,y) = min (η (t,y)) d.etaMax := hup hy
      exact h'.symm ▸ min_le_right _ _
  · intro x hx y hy
    have hu : uIoc y x ⊆ J := uIoc_subset_uIcc.trans (uIcc_subset_Icc hy hx)
    have hAE : ∀ᵐ z ∂volume.restrict (uIoc y x), ‖deriv (fun z => η (t,z)) z‖ ≤ L := by
      filter_upwards [ae_restrict_of_ae hderiv, ae_restrict_of_ae_restrict_of_subset hu hbound,
        ae_restrict_mem measurableSet_uIoc] with z hDz hz hz'
      rw [Real.norm_eq_abs, hDz]
      have hv := pow_le_pow_left₀ (abs_nonneg z) (abs_le.mpr (hu hz')) 2
      have hex : Real.exp (1 * z^2) ≤ Real.exp (R^2) := by
        simpa only [one_mul, Real.exp_le_exp, sq_abs] using hv
      exact hz.trans (mul_le_mul_of_nonneg_left hex hCb)
    have hi := intervalIntegral.norm_integral_le_of_norm_le_const_ae ((ae_restrict_iff' measurableSet_uIoc).mp hAE)
    rw [(hAC y x).integral_deriv_eq_sub, Real.norm_eq_abs] at hi
    exact hi

/-- The subcritical condition for the one-dimensional exponents used in
the real-factor proof. -/
theorem real_factor_zhang_exponents : (1 : ℝ) / 4 + 2 / 4 < 1 := by norm_num

/-- The generator bound of the real-factor Lyapunov function (1+y^2)
follows from the original one-sided drift estimate and bounded diffusion. -/
theorem real_factor_lyapunov_bound (d : OriginalLSVCoefficientValues) (t y : ℝ)
    (ht : t ∈ Icc 0 d.T) :
    2 * y * d.b (t,y) + (d.eta (t,y))^2 ≤
      (2 * d.Cd + d.etaMax^2) * (1 + y^2) := by
  have hη := d.eta_bounds t ht y
  have hs := pow_le_pow_left₀ hη.1.le hη.2 2
  have hb := d.b_one_sided t ht y
  nlinarith only [hs, hb, mul_nonneg (sq_nonneg d.etaMax) (sq_nonneg y)]

end LSV.OriginalLSVCoefficientValues
