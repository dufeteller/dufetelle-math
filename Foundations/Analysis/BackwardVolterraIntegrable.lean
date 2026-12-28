/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.BackwardVolterraOperator

/-! Backward Volterra integration of integrable time fields and the
mixed integral pairing with the forward operator. -/

open MeasureTheory Set Filter
open scoped ENNReal

set_option autoImplicit false

namespace DufetelleMath.Analysis.BoundedVolterraKernel

variable {T : ℝ} (K : BoundedVolterraKernel T)

private noncomputable def backwardRaw (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ r in Ioi t, K.kernel (t,r)*f r ∂volume.restrict (Ioc 0 T)

private theorem backwardRaw_eq_intervalIntegral (f : ℝ → ℝ) {t : ℝ} (ht : t ∈ Ioc 0 T) :
    K.backwardRaw f t = ∫ r in t..T, K.kernel (t,r)*f r := by
  have he : Ioi t ∩ Ioc 0 T = Ioc t T := by
    ext r
    exact ⟨fun hr => ⟨hr.1,hr.2.2⟩,fun hr => ⟨hr.1,⟨ht.1.trans hr.1,hr.2⟩⟩⟩
  rw [backwardRaw,Measure.restrict_restrict measurableSet_Ioi,he,intervalIntegral.integral_of_le ht.2]

private theorem aestronglyMeasurable_backwardRaw {f : ℝ → ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict (Ioc 0 T))) :
    AEStronglyMeasurable (K.backwardRaw f) (volume.restrict (Ioc 0 T)) := by
  let g := hf.mk f
  let A : Set (ℝ × ℝ) := {z | z.1 < z.2}
  let H := fun z : ℝ × ℝ => K.kernel z*g z.2
  have hM : Measurable H := K.measurable_kernel.mul (hf.measurable_mk.comp measurable_snd)
  have hA : MeasurableSet A := measurableSet_lt measurable_fst measurable_snd
  have he : K.backwardRaw f = fun t => ∫ r, A.indicator H (t,r) ∂volume.restrict (Ioc 0 T) := by
    funext t
    rw [show (∫ r, A.indicator H (t,r) ∂volume.restrict (Ioc 0 T)) =
      ∫ r, (Ioi t).indicator (fun r => H (t,r)) r ∂volume.restrict (Ioc 0 T) from rfl,
      integral_indicator measurableSet_Ioi]
    unfold backwardRaw
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae hf.ae_eq_mk] with r hr
    change K.kernel (t,r)*f r = K.kernel (t,r)*g r
    rw [hr]
  rw [he]
  exact (hM.indicator hA).stronglyMeasurable.integral_prod_right'.aestronglyMeasurable

private theorem integrable_backward_slice {g : ℝ → ℝ} (hg : Integrable g (volume.restrict (Ioc 0 T)))
    {t : ℝ} (ht : t ∈ Ioc 0 T) :
    IntegrableOn (fun r => K.kernel (t,r)*g r) (Ioi t) (volume.restrict (Ioc 0 T)) := by
  have hm : Measurable (fun r => K.kernel (t,r)) :=
    K.measurable_kernel.comp (measurable_const.prodMk measurable_id)
  have hi := hg.integrableOn (s := Ioi t)
  apply (hi.abs.const_mul K.bound).mono' (hm.aestronglyMeasurable.mul hi.aestronglyMeasurable)
  filter_upwards [ae_restrict_mem measurableSet_Ioi,ae_restrict_of_ae
    (ae_restrict_mem (μ := volume) measurableSet_Ioc)] with r htr hr
  rw [Real.norm_eq_abs,Pi.mul_apply,abs_mul]
  exact mul_le_mul_of_nonneg_right (K.kernel_le t r ht.1 htr hr.2) (abs_nonneg _)

/-- The bounded backward kernel is integrable on each suffix
against an integrable field on the horizon. -/
theorem intervalIntegrable_backward_of_integrable {g : ℝ → ℝ}
    (hg : Integrable g (volume.restrict (Ioc 0 T))) {t : ℝ} (ht : t ∈ Ioc 0 T) :
    IntervalIntegrable (fun r => K.kernel (t,r)*g r) volume t T := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.2]
  have h := K.integrable_backward_slice hg ht
  have he : Ioi t ∩ Ioc 0 T = Ioc t T := by
    ext r
    exact ⟨fun hr => ⟨hr.1,hr.2.2⟩,fun hr => ⟨hr.1,⟨ht.1.trans hr.1,hr.2⟩⟩⟩
  simpa only [IntegrableOn,Measure.restrict_restrict measurableSet_Ioi,he] using h

/-- The backward integral of an integrable field is essentially
bounded, with the uniform kernel bound times its (L^1) norm. -/
theorem memLp_top_backward_integrable {g : ℝ → ℝ}
    (hg : Integrable g (volume.restrict (Ioc 0 T))) :
    MemLp (fun t => ∫ r in t..T, K.kernel (t,r)*g r) ∞ (volume.restrict (Ioc 0 T)) := by
  let ν := volume.restrict (Ioc 0 T)
  have hMeas : AEStronglyMeasurable (K.backwardRaw g) ν :=
    K.aestronglyMeasurable_backwardRaw hg.aestronglyMeasurable
  have hEq : K.backwardRaw g =ᵐ[ν] fun t => ∫ r in t..T, K.kernel (t,r)*g r := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact K.backwardRaw_eq_intervalIntegral g ht
  refine (MemLp.of_bound hMeas (K.bound*(∫ r, |g r| ∂ν)) ?_).ae_eq hEq
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  let νt := ν.restrict (Ioi t)
  have hB : ∀ᵐ r ∂νt, |K.kernel (t,r)*g r| ≤ K.bound*|g r| := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi,ae_restrict_of_ae
      (ae_restrict_mem (μ := volume) measurableSet_Ioc)] with r htr hr
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (K.kernel_le t r ht.1 htr hr.2) (abs_nonneg _)
  have hI := K.integrable_backward_slice hg ht
  change ‖∫ r, K.kernel (t,r)*g r ∂νt‖ ≤ _
  calc
    _ ≤ ∫ r, |K.kernel (t,r)*g r| ∂νt := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
        (μ := νt) (fun r => K.kernel (t,r)*g r)
    _ ≤ ∫ r, K.bound*|g r| ∂νt :=
      integral_mono_ae hI.abs (hg.integrableOn.abs.const_mul _) hB
    _ ≤ _ := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left
        (integral_mono_measure Measure.restrict_le_self (ae_of_all _ fun _ => abs_nonneg _) hg.abs)
        K.bound_nonneg

/-- The mixed integral pairing transposes the forward bounded-class
operator against an arbitrary integrable backward input. -/
theorem integral_operator_mul_eq_backward_integrable (hT : 0 ≤ T) (f : TimeLinf T)
    {g : ℝ → ℝ} (hg : Integrable g (volume.restrict (Ioc 0 T))) :
    (∫ t, K.operator hT f t*g t ∂volume.restrict (Ioc 0 T)) =
      ∫ s, f s*(∫ t in s..T, K.kernel (s,t)*g t) ∂volume.restrict (Ioc 0 T) := by
  let ν := volume.restrict (Ioc 0 T)
  let A : Set (ℝ × ℝ) := {z | z.1 < z.2}
  let H := fun z : ℝ × ℝ => K.kernel z*f z.1*g z.2
  have hA : MeasurableSet A := measurableSet_lt measurable_fst measurable_snd
  have hH : IntegrableOn H A (ν.prod ν) := by
    have hm : AEStronglyMeasurable H (ν.prod ν) :=
      (K.measurable_kernel.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f).comp_fst).mul
        hg.aestronglyMeasurable.comp_snd
    have hIF : Integrable f ν := (Lp.memLp f).integrable le_top
    have hBound := ((hIF.abs.mul_prod hg.abs).const_mul K.bound).integrableOn (s := A)
    apply hBound.mono' hm.restrict
    filter_upwards [ae_restrict_mem hA,ae_restrict_of_ae
      (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem (μ := volume) measurableSet_Ioc)),
      ae_restrict_of_ae
      (Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem (μ := volume) measurableSet_Ioc))]
      with z hz hs ht
    change ‖K.kernel z*f z.1*g z.2‖ ≤ K.bound*(|f z.1| *|g z.2|)
    rw [Real.norm_eq_abs,abs_mul,abs_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_right (K.kernel_le z.1 z.2 hs.1 hz ht.2)
      (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  have hI := hH.integrable_indicator hA
  calc
    _ = ∫ t, (∫ s, A.indicator H (s,t) ∂ν) ∂ν := by
      apply integral_congr_ae
      filter_upwards [K.operator_ae_eq_applyFun hT f] with t ht
      rw [ht]
      have hInd : (fun s => A.indicator H (s,t)) =
          fun s => (Iio t).indicator (fun s => K.kernel (s,t)*f s) s*g t := by
        funext s
        by_cases hs : s < t
        · rw [indicator_of_mem (show (s,t) ∈ A from hs),indicator_of_mem (show s ∈ Iio t from hs)]
        · rw [indicator_of_notMem (show (s,t) ∉ A from hs),indicator_of_notMem (show s ∉ Iio t from hs),zero_mul]
      rw [hInd, integral_mul_const,integral_indicator measurableSet_Iio,applyFun]
    _ = ∫ s, (∫ t, A.indicator H (s,t) ∂ν) ∂ν := (integral_integral_swap (f := fun s t => A.indicator H (s,t)) hI).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have hInd : (fun t => A.indicator H (s,t)) =
          fun t => f s*(Ioi s).indicator (fun t => K.kernel (s,t)*g t) t := by
        funext t
        by_cases ht : s < t
        · rw [indicator_of_mem (show (s,t) ∈ A from ht),indicator_of_mem (show t ∈ Ioi s from ht)]
          dsimp only [H]
          ring
        · rw [indicator_of_notMem (show (s,t) ∉ A from ht),indicator_of_notMem (show t ∉ Ioi s from ht),mul_zero]
      rw [hInd,integral_const_mul,integral_indicator measurableSet_Ioi]
      congr 1
      exact K.backwardRaw_eq_intervalIntegral g hs

/-- On integrable time fields, the backward Volterra equation has a
unique solution. Its difference from the source is essentially
bounded, so the bounded resolvent suffices for the correction. -/
theorem exists_backward_solution_of_integrable (hT : 0 ≤ T) {l : ℝ → ℝ}
    (hl : Integrable l (volume.restrict (Ioc 0 T))) :
    ∃ c : TimeLinf T,
      (∀ᵐ t ∂volume.restrict (Ioc 0 T),
        (l t+c t) + (∫ r in t..T, K.kernel (t,r)*(l r+c r)) = l t) ∧
      (∀ v : ℝ → ℝ, Integrable v (volume.restrict (Ioc 0 T)) →
        (∀ᵐ t ∂volume.restrict (Ioc 0 T), v t+(∫ r in t..T, K.kernel (t,r)*v r) = l t) →
        v =ᵐ[volume.restrict (Ioc 0 T)] fun t => l t+c t) := by
  let ν := volume.restrict (Ioc 0 T)
  let b := fun t => ∫ r in t..T, K.kernel (t,r)*l r
  have hb : MemLp b ∞ ν := K.memLp_top_backward_integrable hl
  let B := K.backwardOperator hT
  obtain ⟨S,hLeft,hRight⟩ := K.exists_backward_resolvent hT
  let w := hb.toLp b
  let c := S (-w)
  have hc : c+B c = -w := by
    have h := congrArg (fun L : TimeLinf T →L[ℝ] TimeLinf T => L (-w)) hLeft
    simpa only [B,c,mul_apply_eq_comp,ContinuousLinearMap.comp_apply,add_apply,one_apply_eq_self] using h
  have hcI : Integrable c ν := (Lp.memLp c).integrable le_top
  have hA : ∀ᵐ t ∂ν, (l t+c t)+(∫ r in t..T, K.kernel (t,r)*(l r+c r)) = l t := by
    filter_upwards [Lp.coeFn_add c (B c),Lp.coeFn_neg w,hb.coeFn_toLp,
      K.backwardOperator_ae_eq hT c,ae_restrict_mem measurableSet_Ioc] with t hPlus hNeg hw hC ht
    rw [hc,Pi.add_apply,hNeg,Pi.neg_apply,hw,
      show B c t = ∫ r in t..T, K.kernel (t,r)*c r from hC] at hPlus
    simp_rw [mul_add]
    rw [intervalIntegral.integral_add (K.intervalIntegrable_backward_of_integrable hl ht)
      (K.intervalIntegrable_backward_of_integrable hcI ht)]
    change (l t+c t)+(b t+∫ r in t..T, K.kernel (t,r)*c r) = _
    linarith only [hPlus]
  refine ⟨c,hA,?_⟩
  intro v hv hV
  let u := fun t => v t-(l t+c t)
  have hu : Integrable u ν := hv.sub (hl.add hcI)
  have hU : ∀ᵐ t ∂ν, u t+(∫ r in t..T, K.kernel (t,r)*u r) = 0 := by
    filter_upwards [hA,hV,ae_restrict_mem measurableSet_Ioc] with t hA hV ht
    dsimp only [u]
    simp_rw [mul_sub]
    have hI := K.intervalIntegrable_backward_of_integrable (hl.add hcI) ht
    have hI' : IntervalIntegrable (fun r => K.kernel (t,r)*(l r+c r)) volume t T := hI
    rw [intervalIntegral.integral_sub (K.intervalIntegrable_backward_of_integrable hv ht) hI']
    linarith only [hA,hV]
  have huTop : MemLp u ∞ ν := by
    have hh := (K.memLp_top_backward_integrable hu).neg
    apply hh.ae_eq
    filter_upwards [hU] with t ht
    change -(∫ r in t..T, K.kernel (t,r)*u r) = u t
    linarith only [ht]
  let U := huTop.toLp u
  have hU' : U+B U = 0 := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_add U (B U),Lp.coeFn_zero ℝ ∞ ν,huTop.coeFn_toLp,
      K.backwardOperator_ae_eq hT U,hU,ae_restrict_mem measurableSet_Ioc]
      with t hPlus hZero hUt hB ht htI
    rw [hPlus,Pi.add_apply,show U t = u t from hUt,
      show B U t = ∫ r in t..T, K.kernel (t,r)*U r from hB,hZero,Pi.zero_apply,← ht]
    congr 1
    rw [intervalIntegral.integral_of_le htI.2,intervalIntegral.integral_of_le htI.2]
    apply integral_congr_ae
    filter_upwards [huTop.coeFn_toLp.filter_mono
      (ae_mono (Measure.restrict_mono (Ioc_subset_Ioc_left htI.1.le) le_rfl))] with r hr
    rw [hr]
  have hUZ : U = 0 := by
    have h := congrArg (fun L : TimeLinf T →L[ℝ] TimeLinf T => L U) hRight
    change (S*(1+B)) U = U at h
    simpa only [mul_apply_eq_comp,ContinuousLinearMap.comp_apply,add_apply,one_apply_eq_self,hU',map_zero]
      using h.symm
  filter_upwards [huTop.coeFn_toLp,Lp.coeFn_zero ℝ ∞ ν] with t ht hZ
  change U t = u t at ht
  rw [hUZ,hZ,Pi.zero_apply] at ht
  exact (sub_eq_zero.mp ht.symm)

end DufetelleMath.Analysis.BoundedVolterraKernel
