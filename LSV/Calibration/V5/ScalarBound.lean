/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.ScalarSmoothing
import LSV.GaussianTimeConvolution

/-!
# A uniform upper estimate for the actual scalar density

Pair the integral formula at s with the defect from s to t. Integrating
the resulting estimate costs two beta integrals with strictly positive
parameters. This yields the input to parametrix identification.
-/

open MeasureTheory Set Real Filter
open scoped NNReal
set_option autoImplicit false
set_option maxHeartbeats 650000
namespace LSV.Calibration.V5
noncomputable section

attribute [local irreducible] scalarTerminalFrozenGaussian scalarTerminalDefect

private def beta (a b : ℝ) := Gamma a * Gamma b / Gamma (a+b)

private theorem time_bound {f : ℝ → ℝ} {a b t C : ℝ} (ht : 0 < t)
    (ha : 0 < a) (hb : 0 < b) (hi : IntegrableOn f (Ioc 0 t))
    (h : ∀ s ∈ Ioo 0 t, |f s| ≤ C * (s^(a-1)*(t-s)^(b-1))) :
    |∫ s in Ioc 0 t, f s| ≤ C * (t^(a+b-1)*beta a b) := by
  have hj := ((gaussianTime_beta_intervalIntegrable a b t ha hb ht).1).const_mul C
  have he : ∀ᵐ s ∂volume.restrict (Ioc 0 t), |f s| ≤ C * (s^(a-1)*(t-s)^(b-1)) := by
    rw [← restrict_Ioo_eq_restrict_Ioc]
    exact (ae_restrict_mem measurableSet_Ioo).mono h
  refine (abs_integral_le_integral_abs).trans ((integral_mono_ae hi.abs hj he).trans_eq ?_)
  rw [integral_const_mul,← intervalIntegral.integral_of_le ht.le,gaussianTime_beta_integral _ _ _ ha hb ht]
  rfl

variable {a : ℝ × ℝ → ℝ} {T : ℝ} {Q : ℝ → ProbabilityMeasure ℝ}

namespace Elliptic
variable (H : Elliptic a T) (hQ : PriceEquation a T Q)

include H hQ in
theorem pairing {t : ℝ} (ht : t ∈ Ioc 0 T) {f : ℝ → ℝ} (hf : Measurable f)
    {B : ℝ} (hb : ∀ x, |f x| ≤ B) :
    IntegrableOn (fun s => ∫ y, f y * scalarTerminalDefectLaw Q a t (s,y)) (Ioc 0 t) ∧
    (∫ x, f x ∂(Q t : Measure ℝ)) = (∫ y, f y * leading a Q (t,y)) +
      ∫ s in Ioc 0 t, ∫ y, f y * scalarTerminalDefectLaw Q a t (s,y) := by
  have hl : ∀ᵐ s ∂volume.restrict (Icc 0 t), LipschitzWith H.K (fun x => a (s,x)) :=
    (ae_restrict_mem measurableSet_Icc).mono fun s hs => H.lip s ⟨hs.1,hs.2.trans ht.2⟩
  have hi := scalarTerminalDefectLaw_integrable Q hQ.1 a H.measurable t H.lo H.hi ht.1
    H.positive (fun s hs => H.bounds s ⟨hs.1,hs.2.trans ht.2⟩) H.K hl
  have hh := scalarTerminalDefectLaw_bounded_integrable Q hQ.1 a H.measurable t H.lo H.hi ht.1
    H.positive (fun s hs => H.bounds s ⟨hs.1,hs.2.trans ht.2⟩) H.K hl f hf B hb
  have hm : Measurable (fun x => duhamel a Q (t,x)) :=
    (measurable_duhamel H.measurable hQ.1).comp (measurable_const.prodMk measurable_id)
  obtain ⟨_,hp,he⟩ := hQ.density H.measurable H.positive H.bounds H.lip ht
  have hg := (H.leading_slice Q ht).integrable.bdd_mul hf.aestronglyMeasurable (ae_of_all _ hb)
  have hv := hi.integral_prod_right.bdd_mul hf.aestronglyMeasurable (ae_of_all _ hb)
  refine ⟨hh.integral_prod_left,?_⟩
  rw [he,integral_withDensity_ofReal _ _ hm.aemeasurable hp]
  simp only [duhamel]
  simp_rw [mul_comm _ (f _),mul_add]
  rw [integral_add hg hv,integral_integral_swap hh]
  simp_rw [integral_const_mul]

def C₀ := H.error*H.first*gaussianHeight H.v
def C₁ := H.error*H.error*gaussianHeight H.v
def C₂ := H.C₀ + H.C₁ * √T * beta 1 (1/4)

private theorem defect_product {s t : ℝ} (hs : 0 < s) (hst : s < t) (ht : t ≤ T)
    (Q : ℝ → ProbabilityMeasure ℝ) (y : ℝ) :
    |∫ x, scalarTerminalDefect a s t x y * leading a Q (s,x)| ≤
      H.C₀ * (t-s)^(-(3/4:ℝ)) * s^(-(1/4:ℝ)) := by
  have hu := sub_pos.mpr hst
  refine ((H.defect_slice hs.le hst ht y).pair (H.leading_slice Q ⟨hs,hst.le.trans ht⟩)
    hu hs).trans_eq ?_
  rw [show -(3/4:ℝ) = -(1/2:ℝ) + -(1/4:ℝ) by norm_num,rpow_add hu]
  unfold C₀
  ring

private theorem defect_product' {r s t : ℝ} (hr : 0 ≤ r) (hrs : r < s)
    (hst : s < t) (ht : t ≤ T) (Q : ℝ → ProbabilityMeasure ℝ) (y : ℝ) :
    |∫ x, scalarTerminalDefect a s t x y * scalarTerminalDefectLaw Q a s (r,x)| ≤
      H.C₁ * (t-s)^(-(3/4:ℝ)) * (s-r)^(-(3/4:ℝ)) := by
  have hu := sub_pos.mpr hst
  have hv := sub_pos.mpr hrs
  refine ((H.defect_slice (hr.trans hrs.le) hst ht y).pair
    (H.defect_law_slice Q hr hrs (hst.le.trans ht)) hu hv).trans_eq ?_
  rw [show -(3/4:ℝ) = -(1/2:ℝ) + -(1/4:ℝ) by norm_num,rpow_add hu,rpow_add hv]
  unfold C₁
  ring

include hQ in
theorem defect_improved {s t : ℝ} (hs : 0 < s) (hst : s < t) (ht : t ≤ T)
    (y : ℝ) : |scalarTerminalDefectLaw Q a t (s,y)| ≤
      H.C₂ * (s^(-(1/4:ℝ)) * (t-s)^(-(3/4:ℝ))) := by
  have hm : Measurable (fun x => scalarTerminalDefect a s t x y) :=
    (scalarTerminalDefect_joint_measurable a H.measurable).comp
      ((measurable_const (a := (s,t))).prodMk (measurable_id.prodMk measurable_const))
  obtain ⟨hi,he⟩ := H.pairing hQ (t := s) ⟨hs,hst.le.trans ht⟩ hm
    (H.defect_slice hs.le hst ht y).bound
  have hi' := time_bound (a := 1) (b := 1/4) (C := H.C₁ * (t-s)^(-(3/4:ℝ)))
    hs zero_lt_one (by norm_num) hi (fun r hr => by
      simpa only [sub_self,rpow_zero,one_mul,show (1:ℝ)/4-1 = -(3/4:ℝ) by norm_num] using
        H.defect_product' hr.1.le hr.2 hst ht Q y)
  rw [show (1:ℝ) + 1/4 - 1 = 1/4 by ring] at hi'
  unfold scalarTerminalDefectLaw
  rw [he]
  refine (abs_add_le _ _).trans ((add_le_add (H.defect_product hs hst ht Q y) hi').trans ?_)
  have hpow : s^((1:ℝ)/4) ≤ √T * s^(-(1/4:ℝ)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (sqrt_le_sqrt (hst.le.trans ht)) (by positivity))
    rw [sqrt_eq_rpow,← rpow_add hs]
    norm_num
  have hb : 0 ≤ beta 1 (1/4) :=
    div_nonneg (mul_nonneg (Gamma_pos_of_pos (by norm_num)).le
      (Gamma_pos_of_pos (by norm_num)).le) (Gamma_pos_of_pos (by norm_num)).le
  have hh : 0 ≤ gaussianHeight H.v := by unfold gaussianHeight; positivity
  have hc : 0 ≤ H.C₁ := mul_nonneg (mul_self_nonneg _) hh
  have hu := sub_pos.mpr hst
  have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow hb)
    (show 0 ≤ H.C₁ * (t-s)^(-(3/4:ℝ)) by positivity)
  unfold C₂
  linarith only [h]

def C₃ := |H.first * gaussianHeight H.v| + |H.C₂ * beta (3/4) (1/4)| + 1

theorem C₃_pos : 0 < H.C₃ := by unfold C₃; positivity

include hQ in
theorem duhamel_bound {t : ℝ} (ht : t ∈ Ioc 0 T) (y : ℝ) :
    |duhamel a Q (t,y)| ≤ 1 + H.C₃ * (1+(1/t)^((1:ℝ)/2)) := by
  have hp := ht.1
  let f (s : ℝ) := scalarTerminalDefectLaw Q a t (s,y)
  have he (s : ℝ) (hs : s ∈ Ioo 0 t) :
      |f s| ≤ H.C₂ * (s^((3:ℝ)/4-1) * (t-s)^((1:ℝ)/4-1)) := by
    rw [show (3:ℝ)/4-1 = -(1/4:ℝ) by norm_num,show (1:ℝ)/4-1 = -(3/4:ℝ) by norm_num]
    exact H.defect_improved hQ hs.1 hs.2 ht.2 y
  have hf : Measurable f := (scalarTerminalDefectLaw_measurable Q hQ.1 a H.measurable t).comp
    (measurable_id.prodMk measurable_const)
  have hi : IntegrableOn f (Ioc 0 t) := by
    refine (((gaussianTime_beta_intervalIntegrable (3/4) (1/4) t
      (by norm_num) (by norm_num) hp).1).const_mul H.C₂).mono' hf.aestronglyMeasurable ?_
    rw [← restrict_Ioo_eq_restrict_Ioc]
    exact (ae_restrict_mem measurableSet_Ioo).mono he
  have hv := time_bound hp (by norm_num : (0:ℝ)<3/4) (by norm_num : (0:ℝ)<1/4) hi he
  rw [show (3:ℝ)/4+1/4-1 = 0 by norm_num,rpow_zero,one_mul] at hv
  have hg := (H.leading_slice Q ht).bound y
  have hc : H.first * gaussianHeight H.v ≤ H.C₃ := by
    unfold C₃
    linarith [le_abs_self (H.first * gaussianHeight H.v),abs_nonneg (H.C₂ * beta (3/4) (1/4))]
  have hd : H.C₂ * beta (3/4) (1/4) ≤ H.C₃ := by
    unfold C₃
    linarith [abs_nonneg (H.first * gaussianHeight H.v),le_abs_self (H.C₂ * beta (3/4) (1/4))]
  rw [one_div,inv_rpow hp.le,← rpow_neg hp.le]
  refine (abs_add_le _ _).trans ((add_le_add (hg.trans
    (mul_le_mul_of_nonneg_right hc (by positivity))) (hv.trans hd)).trans ?_)
  linarith

include H hQ in
/-- The historical density interface includes narrow continuity, the
compact-test equation and an upper bound. Score moments are separate. -/
theorem score_density : HasScalarScoreDensityCurve Q a T := by
  let p (z : ℝ × ℝ) := max (duhamel a Q z) 0
  have hm := measurable_duhamel H.measurable hQ.1
  refine ⟨hQ.1,p,hm.max measurable_const,fun _ => le_max_right _ _,H.C₃,H.C₃_pos,?_,hQ.2⟩
  intro t ht
  obtain ⟨hi,hp,he⟩ := hQ.density H.measurable H.positive H.bounds H.lip ht
  have hpt : (fun y => p (t,y)) =ᵐ[volume] (fun y => duhamel a Q (t,y)) :=
    hp.mono fun _ hy => max_eq_left hy
  refine ⟨?_,hi.congr hpt.symm,?_,?_⟩
  · rw [he]
    exact withDensity_congr_ae (hpt.mono fun _ hy => congrArg ENNReal.ofReal hy)
  · have hh : (∫ _ : ℝ, (1:ℝ) ∂(Q t : Measure ℝ)) = 1 := by simp
    have hm' : Measurable (fun x => duhamel a Q (t,x)) :=
      hm.comp (measurable_const.prodMk measurable_id)
    rw [he,integral_withDensity_ofReal _ _ hm'.aemeasurable hp] at hh
    rw [integral_congr_ae hpt]
    simpa only [smul_eq_mul,mul_one] using hh
  exact ae_of_all _ fun y => (max_le (le_abs_self _) (abs_nonneg _)).trans (H.duhamel_bound hQ ht y)

end Elliptic
end
end LSV.Calibration.V5
