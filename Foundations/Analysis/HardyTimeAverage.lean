/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.BoundedVolterraOperator
import Mathlib.Analysis.Normed.Ring.Units

/-! Normalized causal time averages and the short-time half-Hardy
inversion in L∞. -/

open Set MeasureTheory Filter
open scoped ENNReal Topology

set_option autoImplicit false

namespace DufetelleMath.Analysis

/-- A bounded nonnegative time weight, extended measurably to the
real line. -/
structure HardyTimeWeight (T : ℝ) where
  weight : ℝ → ℝ
  measurable_weight : Measurable weight
  upper : ℝ
  upper_nonneg : 0 ≤ upper
  nonneg (s : ℝ) : 0 ≤ weight s
  weight_le (s : ℝ) : weight s ≤ upper

namespace HardyTimeWeight

variable {T : ℝ} (b : HardyTimeWeight T)

private def kernel : BoundedVolterraKernel T where
  kernel z := b.weight z.1
  measurable_kernel := b.measurable_weight.comp measurable_fst
  bound := b.upper
  bound_nonneg := b.upper_nonneg
  kernel_le s _ _ _ _ := (abs_of_nonneg (b.nonneg s)).trans_le (b.weight_le s)

private noncomputable abbrev μ (T : ℝ) : Measure ℝ := volume.restrict (Ioc 0 T)

/-- Weighted prefix average on real representatives. -/
noncomputable def applyFun (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  b.kernel.applyFun f t/b.kernel.applyFun (fun _ => 1) t

/-- On the time horizon, the average is the ratio of the ordinary
time integrals over the prefix. -/
theorem applyFun_eq_intervalIntegral (f : ℝ → ℝ) {t : ℝ} (ht : t ∈ Ioc 0 T) :
    b.applyFun f t = (∫ s in 0..t, b.weight s*f s)/(∫ s in 0..t, b.weight s) := by
  rw [applyFun,b.kernel.applyFun_eq_intervalIntegral _ ht,b.kernel.applyFun_eq_intervalIntegral _ ht]
  simp only [kernel,mul_one]

private theorem abs_applyFun_le (f : TimeLinf T) (t : ℝ) :
    |b.applyFun f t| ≤ ‖f‖ := by
  let ν := (μ T).restrict (Iio t)
  have hLp : ∀ᵐ s ∂ν, |f s| ≤ ‖f‖ := by
    have h := ae_norm_le_norm_LpTop (μ T) f
    simpa only [Real.norm_eq_abs] using h.filter_mono ae_restrict_le
  have hB : Integrable b.weight ν := by
    apply Integrable.of_bound b.measurable_weight.aestronglyMeasurable b.upper
    exact ae_of_all _ fun s => by rw [Real.norm_eq_abs,abs_of_nonneg (b.nonneg s)]; exact b.weight_le s
  have hI : Integrable (fun s => b.weight s*f s) ν := by
    apply Integrable.of_bound (b.measurable_weight.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f).restrict)
      (b.upper*‖f‖)
    filter_upwards [hLp] with s hs
    change ‖b.weight s*f s‖ ≤ b.upper*‖f‖
    rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (b.nonneg s),Real.norm_eq_abs]
    exact mul_le_mul (b.weight_le s) hs (abs_nonneg _) b.upper_nonneg
  have hDen : 0 ≤ ∫ s, b.weight s ∂ν := integral_nonneg b.nonneg
  have hNumer :
      |∫ s, b.weight s*f s ∂ν| ≤ (∫ s, b.weight s ∂ν)*‖f‖ := by
    refine (norm_integral_le_integral_norm (μ := ν) (fun s => b.weight s*f s)).trans ?_
    rw [← integral_mul_const]
    apply integral_mono_ae hI.norm (hB.mul_const _)
    filter_upwards [hLp] with s hs
    rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (b.nonneg s),Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hs (b.nonneg s)
  change |(∫ s, b.weight s*f s ∂ν)/(∫ s, b.weight s*1 ∂ν)| ≤ ‖f‖
  simp only [mul_one,abs_div,abs_of_nonneg hDen]
  rcases hDen.eq_or_lt with h | h
  · rw [← h,div_zero]
    exact norm_nonneg _
  · apply (div_le_iff₀ h).2
    simpa only [mul_comm] using hNumer

private theorem ae_eq_operator_div (hT : 0 ≤ T) (f : TimeLinf T) :
    b.applyFun f =ᵐ[μ T] fun t =>
      (b.kernel.operator hT f) t/(b.kernel.operator hT (oneLpTop (μ T))) t := by
  filter_upwards [b.kernel.operator_ae_eq_applyFun hT f,
    b.kernel.operator_ae_eq_applyFun hT (oneLpTop (μ T))] with t hf hOne
  have he : b.kernel.applyFun (oneLpTop (μ T)) t = b.kernel.applyFun (fun _ => 1) t := by
    unfold BoundedVolterraKernel.applyFun
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae (oneLpTop_ae (μ T))] with s hs
    rw [hs]
  exact congrArg₂ (· / ·) hf.symm (hOne.trans he).symm

private theorem memLp_applyFun (hT : 0 ≤ T) (f : TimeLinf T) :
    MemLp (b.applyFun f) ∞ (μ T) := by
  refine MemLp.of_bound ?_ ‖f‖ (ae_of_all _ fun t => ?_)
  · exact ((Lp.aestronglyMeasurable (b.kernel.operator hT f)).div₀
      (Lp.aestronglyMeasurable (b.kernel.operator hT (oneLpTop (μ T))))).congr
        (b.ae_eq_operator_div hT f).symm
  · simpa only [Real.norm_eq_abs] using b.abs_applyFun_le f t

private noncomputable def linear (hT : 0 ≤ T) : TimeLinf T →ₗ[ℝ] TimeLinf T where
  toFun f := (b.memLp_applyFun hT f).toLp (b.applyFun f)
  map_add' f g := by
    apply Lp.ext
    filter_upwards [(b.memLp_applyFun hT (f+g)).coeFn_toLp,
      (b.memLp_applyFun hT f).coeFn_toLp, (b.memLp_applyFun hT g).coeFn_toLp,
      Lp.coeFn_add ((b.memLp_applyFun hT f).toLp (b.applyFun f))
        ((b.memLp_applyFun hT g).toLp (b.applyFun g)),
      b.ae_eq_operator_div hT (f+g), b.ae_eq_operator_div hT f, b.ae_eq_operator_div hT g,
      Lp.coeFn_add (b.kernel.operator hT f) (b.kernel.operator hT g)] with t h₁ hf hg h₂ h₃ h₄ h₅ h₆
    rw [h₁,h₂,Pi.add_apply,hf,hg,h₃,h₄,h₅,map_add,h₆,Pi.add_apply,add_div]
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [(b.memLp_applyFun hT (c • f)).coeFn_toLp, (b.memLp_applyFun hT f).coeFn_toLp,
      Lp.coeFn_smul c ((b.memLp_applyFun hT f).toLp (b.applyFun f)),
      b.ae_eq_operator_div hT (c • f), b.ae_eq_operator_div hT f,
      Lp.coeFn_smul c (b.kernel.operator hT f)] with t h₁ hf h₂ h₃ h₄ h₅
    simp only [RingHom.id_apply]
    rw [h₁,h₂,Pi.smul_apply,hf,h₃,h₄,map_smul,h₅,Pi.smul_apply]
    simp only [smul_eq_mul]
    ring

/-- The Hardy time average is a causal contraction on the actual
essential-supremum space. -/
noncomputable def operator (hT : 0 ≤ T) : TimeLinf T →L[ℝ] TimeLinf T :=
  (b.linear hT).mkContinuous 1 fun f => by
    rw [one_mul]
    have h := Lp.norm_le_of_ae_bound (f := b.linear hT f) (norm_nonneg f) ?_
    · simpa only [ENNReal.toReal_top,inv_zero,Real.rpow_zero,one_mul] using h
    · filter_upwards [(b.memLp_applyFun hT f).coeFn_toLp] with t ht
      change ‖((b.memLp_applyFun hT f).toLp _) t‖ ≤ _
      rw [ht,Real.norm_eq_abs]
      exact b.abs_applyFun_le f t

theorem operator_ae_eq_applyFun (hT : 0 ≤ T) (f : TimeLinf T) :
    (b.operator hT f : ℝ → ℝ) =ᵐ[μ T] b.applyFun f :=
  (b.memLp_applyFun hT f).coeFn_toLp

theorem norm_operator_le_one (hT : 0 ≤ T) : ‖b.operator hT‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- On a positive weight band, the normalized average fixes the
constant one. -/
theorem operator_oneLpTop (hT : 0 ≤ T) {bmin : ℝ} (hbmin : 0 < bmin)
    (hb : ∀ s, bmin ≤ b.weight s) :
    b.operator hT (oneLpTop (μ T)) = oneLpTop (μ T) := by
  apply Lp.ext
  filter_upwards [b.operator_ae_eq_applyFun hT (oneLpTop (μ T)), oneLpTop_ae (μ T),
    ae_restrict_mem measurableSet_Ioc] with t hOp hOne ht
  rw [hOp,hOne]
  have hDen : 0 < b.kernel.applyFun (fun _ => 1) t := by
    rw [b.kernel.applyFun_eq_intervalIntegral _ ht]
    simp only [kernel,mul_one]
    have hm : IntervalIntegrable b.weight volume 0 t := by
      apply (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1.le).2
      refine Integrable.of_bound b.measurable_weight.aestronglyMeasurable b.upper (ae_of_all _ fun s => ?_)
      rw [Real.norm_eq_abs,abs_of_nonneg (b.nonneg s)]
      exact b.weight_le s
    have hh := intervalIntegral.integral_mono_on ht.1.le
      (intervalIntegrable_const (c := bmin)) hm (fun s _ => hb s)
    rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at hh
    exact (mul_pos ht.1 hbmin).trans_le hh
  have he : b.kernel.applyFun (oneLpTop (μ T)) t = b.kernel.applyFun (fun _ => 1) t := by
    unfold BoundedVolterraKernel.applyFun
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae (oneLpTop_ae (μ T))] with s hs
    rw [hs]
  rw [applyFun,he,div_self hDen.ne']

/-- The normalized integral depends only on the earlier prefix of
the leverage input. -/
theorem operator_causal (hT : 0 ≤ T) {u : ℝ} {f g : TimeLinf T}
    (h : (f : ℝ → ℝ) =ᵐ[(μ T).restrict (Iic u)] (g : ℝ → ℝ)) :
    (b.operator hT f : ℝ → ℝ) =ᵐ[(μ T).restrict (Iic u)] (b.operator hT g : ℝ → ℝ) := by
  filter_upwards [ae_restrict_of_ae (b.operator_ae_eq_applyFun hT f),
    ae_restrict_of_ae (b.operator_ae_eq_applyFun hT g),ae_restrict_mem measurableSet_Iic] with t hf hg htu
  rw [hf,hg,applyFun,applyFun]
  congr 1
  apply integral_congr_ae
  have hμ : (μ T).restrict (Iio t) ≤ (μ T).restrict (Iic u) :=
    Measure.restrict_mono (by intro s hs; exact (show s < t from hs).le.trans htu) le_rfl
  filter_upwards [h.filter_mono (ae_mono hμ)] with s hs
  rw [hs]

/-- The short-time market Jacobian, one minus half the weighted
Hardy average plus a small error, has a two-sided bounded inverse.
The estimate uses the measured operator norm bound of the error. -/
theorem exists_inverse_shortTime_halfHardy (hT : 0 ≤ T)
    (E : TimeLinf T →L[ℝ] TimeLinf T) {ε : ℝ} (hε : ε < 1/2) (hE : ‖E‖ ≤ ε) :
    let J := 1-(1/2:ℝ) • b.operator hT+E
    ∃ N : TimeLinf T →L[ℝ] TimeLinf T, J*N = 1 ∧ N*J = 1 ∧ ‖N‖ ≤ 1/(1/2-ε) := by
  let Q := (1/2:ℝ) • b.operator hT-E
  have hQ : ‖Q‖ ≤ 1/2+ε := by
    refine (norm_sub_le _ _).trans (add_le_add ?_ hE)
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
    exact (mul_le_mul_of_nonneg_left (b.norm_operator_le_one hT) (by norm_num)).trans_eq (mul_one _)
  have hSmall : ‖Q‖ < 1 := hQ.trans_lt (by linarith only [hε])
  let U := Units.oneSub Q hSmall
  let N : TimeLinf T →L[ℝ] TimeLinf T := (↑U⁻¹ : TimeLinf T →L[ℝ] TimeLinf T)
  have hu : (↑U : TimeLinf T →L[ℝ] TimeLinf T) = 1-Q := Units.val_oneSub Q hSmall
  have hJ : 1-(1/2:ℝ) • b.operator hT+E = 1-Q := by dsimp only [Q]; abel
  have hRight : (1-Q)*N = 1 := by rw [← hu]; exact U.val_inv
  have hLeft : N*(1-Q) = 1 := by rw [← hu]; exact U.inv_val
  refine ⟨N,by rw [hJ,hRight],by rw [hJ,hLeft],?_⟩
  have hN : N = 1+Q*N := by rw [sub_mul,one_mul] at hRight; exact sub_eq_iff_eq_add.mp hRight
  have hI : ‖N‖ ≤ 1+(1/2+ε)*‖N‖ := by
    calc
      ‖N‖ = ‖1+Q*N‖ := congrArg norm hN
      _ ≤ ‖(1:TimeLinf T →L[ℝ] TimeLinf T)‖+‖Q*N‖ := norm_add_le _ _
      _ ≤ _ := add_le_add ContinuousLinearMap.norm_id_le (norm_mul_le _ _ |>.trans
        (mul_le_mul_of_nonneg_right hQ (norm_nonneg _)))
  exact (le_div_iff₀ (sub_pos.mpr hε)).2 (by nlinarith only [hI])

end HardyTimeWeight

end DufetelleMath.Analysis
