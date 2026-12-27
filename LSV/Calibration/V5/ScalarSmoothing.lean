/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.ScalarDensity

/-!
# Smoothing by two applications of the frozen-kernel formula

The L¹ and supremum bounds on each factor yield an integrable power
of the time distance for the pairing. In particular this argument needs
no prior density estimate on the price law.
-/

open MeasureTheory ProbabilityTheory Set Real Filter
open scoped NNReal
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace LSV.Calibration.V5
noncomputable section

def gaussianHeight (v : ℝ) := (√(2*Real.pi*v))⁻¹

/-- Spatial estimates for a kernel, possibly after averaging over one
variable. The budget b includes any singular time factor. -/
structure Slice (v t b : ℝ) (f : ℝ → ℝ) : Prop where
  integrable : Integrable f
  mass : (∫ y, |f y|) ≤ b
  bound : ∀ y, |f y| ≤ b * gaussianHeight v * t^(-(1/2:ℝ))

namespace Slice
variable {v t b s c : ℝ} {f g : ℝ → ℝ}

theorem nonneg (hf : Slice v t b f) : 0 ≤ b :=
  (integral_nonneg (fun _ => abs_nonneg _)).trans hf.mass

theorem pair_left (hf : Slice v t b f) (hg : Slice v s c g) :
    |∫ x, f x * g x| ≤ b * gaussianHeight v * t^(-(1/2:ℝ)) * c := by
  let k := b * gaussianHeight v * t^(-(1/2:ℝ))
  have hk : 0 ≤ k := (abs_nonneg _).trans (hf.bound 0)
  have hi := hg.integrable.bdd_mul hf.integrable.aestronglyMeasurable
    (ae_of_all _ (fun x => hf.bound x))
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ((integral_mono hi.norm
    (hg.integrable.abs.const_mul k) ?_).trans ?_)
  · intro x
    dsimp only
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_right (hf.bound x) (abs_nonneg _)
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hg.mass hk

theorem pair (hf : Slice v t b f) (hg : Slice v s c g) (ht : 0 < t) (hs : 0 < s) :
    |∫ x, f x * g x| ≤ b*c*gaussianHeight v*t^(-(1/4:ℝ))*s^(-(1/4:ℝ)) := by
  have hh : 0 ≤ gaussianHeight v := by unfold gaussianHeight; positivity
  have hb := hf.nonneg
  have hc := hg.nonneg
  have he (r : ℝ) (hr : 0 < r) : r^(-(1/2:ℝ)) = r^(-(1/4:ℝ))*r^(-(1/4:ℝ)) := by
    rw [← rpow_add hr]; norm_num
  have h := hf.pair_left hg
  have k := hg.pair_left hf
  rw [he _ ht] at h
  rw [he _ hs,show (fun x => g x * f x) = (fun x => f x * g x) from funext fun _ => mul_comm _ _] at k
  rcases le_total (t^(-(1/4:ℝ))) (s^(-(1/4:ℝ))) with hts|hst
  · have aux := mul_le_mul_of_nonneg_left hts
      (show 0 ≤ b*c*gaussianHeight v*t^(-(1/4:ℝ)) by positivity)
    linarith only [h,aux]
  have aux := mul_le_mul_of_nonneg_left hst
    (show 0 ≤ b*c*gaussianHeight v*s^(-(1/4:ℝ)) by positivity)
  linarith only [k,aux]

theorem of_gaussian {y : ℝ} (hv : 0 < v) (ht : 0 < t) (hb : 0 ≤ b)
    (hm : Measurable f) (h : ∀ x, |f x| ≤ b * gaussianHeatKernel (v*t) (x-y)) :
    Slice v t b f := by
  have hp := mul_pos hv ht
  let G := gaussianPDFReal y (v*t).toNNReal
  have hG := integrable_gaussianPDFReal y (v*t).toNNReal
  have hle (x) : |f x| ≤ b * G x := by
    simpa only [G,gaussianHeatKernel_sub_eq_pdf _ _ _ hp.le] using h x
  have hi := (hG.const_mul b).mono' hm.aestronglyMeasurable (ae_of_all _ hle)
  refine ⟨hi,(integral_mono hi.abs (hG.const_mul b) hle).trans_eq ?_,fun x => ?_⟩
  · rw [integral_const_mul,integral_gaussianPDFReal_eq_one _
      (Real.toNNReal_pos.mpr hp).ne',mul_one]
  refine (h x).trans ((mul_le_mul_of_nonneg_left (gaussianHeatKernel_le_center _ _ hp) hb).trans_eq ?_)
  simp only [gaussianHeatKernel,zero_pow (by decide : 2 ≠ 0),neg_zero,zero_div,exp_zero,mul_one]
  rw [gaussianHeight,← mul_assoc (2*Real.pi),sqrt_mul (by positivity),mul_inv,
    rpow_neg ht.le,← sqrt_eq_rpow,mul_assoc b]

theorem average (μ : ProbabilityMeasure ℝ) {F : ℝ × ℝ → ℝ} (hm : Measurable F)
    (hf : ∀ x, Slice v t b (fun y => F (x,y))) :
    Slice v t b (fun y => ∫ x, F (x,y) ∂(μ : Measure ℝ)) := by
  obtain ⟨hi,hb⟩ := scalar_probability_kernel_marginal_L1 μ F hm b
    (fun x => (hf x).integrable) (fun x => (hf x).mass)
  refine ⟨hi,hb,fun y => ?_⟩
  have h := norm_integral_le_of_norm_le_const (f := fun x => F (x,y))
    (μ := (μ : Measure ℝ)) (ae_of_all _ fun x => (hf x).bound y)
  simpa only [Real.norm_eq_abs,probReal_univ,mul_one] using h

end Slice

attribute [local irreducible] scalarTerminalFrozenGaussian scalarTerminalDefect

structure Elliptic (a : ℝ × ℝ → ℝ) (T : ℝ) where
  lo : ℝ
  hi : ℝ
  K : ℝ≥0
  positive : 0 < lo
  measurable : Measurable a
  bounds : ∀ t ∈ Icc 0 T, ∀ x, a (t,x) ∈ Icc lo hi
  lip : ∀ t ∈ Icc 0 T, LipschitzWith K (fun x => a (t,x))

variable {a : ℝ × ℝ → ℝ} {T : ℝ} {Q : ℝ → ProbabilityMeasure ℝ}
namespace Elliptic
variable (H : Elliptic a T)

def v := 4*H.hi
def first := scalarFrozenLeadingBudget H.lo H.hi T
def error := (H.K:ℝ)/2*scalarFrozenDefectConstant H.lo H.hi T

theorem error_nonneg : 0 ≤ H.error := mul_nonneg (by positivity)
  (scalarFrozenDefectConstant_nonnegative _ _ _)

theorem v_pos (ht : 0 ≤ T) : 0 < H.v := by
  have hb := H.bounds 0 ⟨le_rfl,ht⟩ 0
  exact mul_pos (by norm_num) (H.positive.trans_le (hb.1.trans hb.2))

theorem leading_slice (Q : ℝ → ProbabilityMeasure ℝ) {t : ℝ} (ht : t ∈ Ioc 0 T) :
    Slice H.v t H.first (fun y => leading a Q (t,y)) := by
  let F (z : ℝ × ℝ) := scalarTerminalFrozenGaussian a 0 t z.1 z.2
  have hm : Measurable F := (scalarTerminalFrozenGaussian_joint_measurable a H.measurable).comp
    ((measurable_const (a := ((0:ℝ),t))).prodMk measurable_id)
  apply Slice.average (Q 0) hm
  intro x
  apply Slice.of_gaussian (y := x) (H.v_pos (ht.1.le.trans ht.2)) ht.1
    (scalarFrozenLeadingBudget_nonneg _ _ _) (hm.comp (measurable_const.prodMk measurable_id))
  intro y
  have he := scalarFrozenSignedKernel_gaussian_bound a H.measurable H.lo H.hi T
    H.positive H.bounds 0 t le_rfl ht.1 ht.2 x y
  have hs : gaussianHeatKernel (H.v*t) (y-x) = gaussianHeatKernel (H.v*t) (x-y) := by
    unfold gaussianHeatKernel
    rw [sub_sq_comm]
  rw [hs]
  simpa only [scalarFrozenSignedKernel,gaussianSpaceTimeKernel,gaussianTimeKernel_one,
    one_mul,sub_zero,F,Function.comp_apply,id_eq,v] using he

theorem defect_estimate {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ T) (x y : ℝ) :
    |scalarTerminalDefect a s t x y| ≤
      H.error*(t-s)^(-(1/2:ℝ))*gaussianHeatKernel (H.v*(t-s)) (x-y) := by
  have he := scalarTerminalDefect_gaussian_bound a H.measurable s t x y H.lo H.hi T
    hst H.positive (by linarith)
    (fun u hu => H.bounds u ⟨hs.trans hu.1,hu.2.trans ht⟩) H.K (H.lip s ⟨hs,hst.le.trans ht⟩)
  rw [gaussianHeatKernel_sub_eq_pdf _ _ _ (mul_pos (H.v_pos (hs.trans (hst.le.trans ht)))
    (sub_pos.mpr hst)).le,rpow_neg (sub_nonneg.mpr hst.le),← sqrt_eq_rpow,← div_eq_mul_inv]
  exact he

theorem defect_slice {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ T) (y : ℝ) :
    Slice H.v (t-s) (H.error*(t-s)^(-(1/2:ℝ))) (fun x => scalarTerminalDefect a s t x y) := by
  have hm := scalarTerminalDefect_joint_measurable a H.measurable
  have h := sub_pos.mpr hst
  exact Slice.of_gaussian (y := y) (H.v_pos (hs.trans (hst.le.trans ht))) h
    (mul_nonneg H.error_nonneg (by positivity))
    (hm.comp ((measurable_const (a := (s,t))).prodMk (measurable_id.prodMk measurable_const)))
    (fun x => H.defect_estimate hs hst ht x y)

theorem defect_law_slice (Q : ℝ → ProbabilityMeasure ℝ)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ T) :
    Slice H.v (t-s) (H.error*(t-s)^(-(1/2:ℝ))) (fun y => scalarTerminalDefectLaw Q a t (s,y)) := by
  let F (z : ℝ × ℝ) := scalarTerminalDefect a s t z.1 z.2
  have hm : Measurable F := (scalarTerminalDefect_joint_measurable a H.measurable).comp
    ((measurable_const (a := (s,t))).prodMk measurable_id)
  apply Slice.average (Q s) hm
  intro x
  have h := sub_pos.mpr hst
  apply Slice.of_gaussian (y := x) (H.v_pos (hs.trans (hst.le.trans ht))) h
    (mul_nonneg H.error_nonneg (by positivity)) (hm.comp (measurable_const.prodMk measurable_id))
  intro y
  have hs' : gaussianHeatKernel (H.v*(t-s)) (y-x) = gaussianHeatKernel (H.v*(t-s)) (x-y) := by
    unfold gaussianHeatKernel
    rw [sub_sq_comm]
  rw [hs']
  exact H.defect_estimate hs hst ht x y

end Elliptic
end
end LSV.Calibration.V5
