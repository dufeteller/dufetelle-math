/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.BoundedVolterraOperator
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! Backward Volterra operators obtained by reflection of the time horizon. -/

open MeasureTheory Set Filter
open scoped ENNReal

set_option autoImplicit false

namespace DufetelleMath.Analysis

/-- Reflection of time preserves Lebesgue measure on the horizon. The
half-open interval can be exchanged with its reflected interval
because its boundary has measure zero. -/
theorem measurePreserving_timeReflection (T : ℝ) :
    MeasurePreserving (fun t : ℝ => T-t)
      (volume.restrict (Ioc 0 T)) (volume.restrict (Ioc 0 T)) := by
  have he : (fun t : ℝ => T-t) ⁻¹' Ioc 0 T = Ico 0 T := by
    ext t
    change (0 < T-t ∧ T-t ≤ T) ↔ (0 ≤ t ∧ t < T)
    constructor <;> intro h <;> constructor <;> linarith only [h.1,h.2]
  have hμ : volume.restrict (Ico 0 T) = volume.restrict (Ioc 0 T) :=
    Measure.restrict_congr_set (Ico_ae_eq_Ioc (μ := volume))
  have h := (volume.measurePreserving_sub_left T).restrict_preimage (s := Ioc 0 T) measurableSet_Ioc
  rwa [he, hμ] at h

/-- Time reflection on essentially bounded time classes. -/
noncomputable def timeReflectionLp (T : ℝ) : TimeLinf T →L[ℝ] TimeLinf T :=
  (Lp.compMeasurePreservingₗᵢ ℝ (fun t : ℝ => T-t) (measurePreserving_timeReflection T)).toContinuousLinearMap

theorem timeReflectionLp_ae (T : ℝ) (f : TimeLinf T) :
    (timeReflectionLp T f : ℝ → ℝ) =ᵐ[volume.restrict (Ioc 0 T)] fun t => f (T-t) :=
  Lp.coeFn_compMeasurePreserving f (measurePreserving_timeReflection T)

theorem timeReflectionLp_involution (T : ℝ) : timeReflectionLp T * timeReflectionLp T = 1 := by
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext
  have hTwice := (measurePreserving_timeReflection T).quasiMeasurePreserving.ae (timeReflectionLp_ae T f)
  filter_upwards [timeReflectionLp_ae T (timeReflectionLp T f), hTwice] with t ht ht'
  change timeReflectionLp T (timeReflectionLp T f) t = f t
  rw [ht, ht', sub_sub_cancel]

namespace BoundedVolterraKernel
variable {T : ℝ} (K : BoundedVolterraKernel T)

private noncomputable def reversedKernel : BoundedVolterraKernel T where
  kernel := {z : ℝ × ℝ | z.2 < T}.indicator (fun z => K.kernel (T-z.2,T-z.1))
  measurable_kernel := (K.measurable_kernel.comp
    ((measurable_const.sub measurable_snd).prodMk (measurable_const.sub measurable_fst))).indicator
    (measurableSet_lt measurable_snd measurable_const)
  bound := K.bound
  bound_nonneg := K.bound_nonneg
  kernel_le s t hs hst ht := by
    by_cases h : t < T
    · rw [indicator_of_mem (show (s,t) ∈ {z : ℝ × ℝ | z.2 < T} from h)]
      exact K.kernel_le (T-t) (T-s) (sub_pos.mpr h) (sub_lt_sub_left hst T) (sub_le_self T hs.le)
    · rw [indicator_of_notMem (show (s,t) ∉ {z : ℝ × ℝ | z.2 < T} from h), abs_zero]
      exact K.bound_nonneg

/-- The suffix operator obtained by reflecting a forward Volterra
operator on both its input and its output. -/
noncomputable def backwardOperator (hT : 0 ≤ T) : TimeLinf T →L[ℝ] TimeLinf T :=
  timeReflectionLp T * K.reversedKernel.operator hT * timeReflectionLp T

/-- The suffix operator represents integration from the observation time
to the end of the horizon. -/
theorem backwardOperator_ae_eq (hT : 0 ≤ T) (f : TimeLinf T) :
    (K.backwardOperator hT f : ℝ → ℝ) =ᵐ[volume.restrict (Ioc 0 T)] fun t =>
      ∫ s in t..T, K.kernel (t,s) * f s := by
  let R := timeReflectionLp T
  let A := K.reversedKernel.operator hT
  let ν := volume.restrict (Ioc 0 T)
  have hR := (measurePreserving_timeReflection T).quasiMeasurePreserving
  have hOut : ∀ᵐ t ∂ν, (A (R f)) (T-t) = K.reversedKernel.applyFun (R f) (T-t) :=
    hR.ae (K.reversedKernel.operator_ae_eq_applyFun hT (R f))
  have htI : ∀ᵐ t ∂ν, t ∈ Ioo 0 T := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae (volume.ae_ne T)] with t ht hne
    exact ⟨ht.1,ht.2.lt_of_ne hne⟩
  have hInput (t : ℝ) (ht : t ∈ Ioo 0 T) :
      (∫ s in 0..T-t, K.reversedKernel.kernel (s,T-t) * R f s) =
        ∫ s in 0..T-t, K.kernel (t,T-s) * f (T-s) := by
    rw [intervalIntegral.integral_of_le (sub_nonneg.mpr ht.2.le),
      intervalIntegral.integral_of_le (sub_nonneg.mpr ht.2.le)]
    apply integral_congr_ae
    have hν : volume.restrict (Ioc 0 (T-t)) ≤ ν :=
      Measure.restrict_mono (Ioc_subset_Ioc_right (sub_le_self T ht.1.le)) le_rfl
    filter_upwards [(timeReflectionLp_ae T f).filter_mono (ae_mono hν)] with s hsf
    change {z : ℝ × ℝ | z.2 < T}.indicator (fun z => K.kernel (T-z.2,T-z.1)) (s,T-t) * R f s = _
    rw [indicator_of_mem (show (s,T-t) ∈ {z : ℝ × ℝ | z.2 < T} from sub_lt_self T ht.1)]
    change K.kernel (T-(T-t),T-s) * R f s = _
    rw [sub_sub_cancel, show R f s = f (T-s) from hsf]
  filter_upwards [timeReflectionLp_ae T (A (R f)), hOut, htI] with t h₁ h₂ ht
  change R (A (R f)) t = _
  rw [h₁, h₂, K.reversedKernel.applyFun_eq_intervalIntegral (R f)
    (show T-t ∈ Ioc 0 T from ⟨sub_pos.mpr ht.2,sub_le_self T ht.1.le⟩), hInput t ht]
  simpa only [sub_sub_cancel, sub_zero] using
    (intervalIntegral.integral_comp_sub_left (a := 0) (b := T-t)
      (fun r => K.kernel (t,r) * f r) T)

/-- The backward operator has a two-sided resolvent, by conjugating the
forward resolvent with time reflection. -/
theorem exists_backward_resolvent (hT : 0 ≤ T) :
    ∃ S : TimeLinf T →L[ℝ] TimeLinf T,
      (1+K.backwardOperator hT)*S = 1 ∧ S*(1+K.backwardOperator hT) = 1 := by
  let R := timeReflectionLp T
  let A := K.reversedKernel.operator hT
  have hR : R*R = 1 := timeReflectionLp_involution T
  obtain ⟨S,hLeft,hRight,_⟩ := K.reversedKernel.exists_resolvent hT
  have he : 1+K.backwardOperator hT = R*(1+A)*R := by
    change 1 + R*A*R = R*(1+A)*R
    rw [mul_add, mul_one, add_mul, hR]
  refine ⟨R*S*R, ?_, ?_⟩
  · rw [he, mul_assoc (R*(1+A)), ← mul_assoc R (R*S), ← mul_assoc R R, hR, one_mul,
      ← mul_assoc (R*(1+A)) S R, mul_assoc R (1+A) S, show (1+A)*S = 1 from hLeft,
      mul_one, hR]
  · rw [he, mul_assoc (R*S), ← mul_assoc R (R*(1+A)), ← mul_assoc R R, hR, one_mul,
      ← mul_assoc (R*S) (1+A) R, mul_assoc R S (1+A), show S*(1+A) = 1 from hRight,
      mul_one, hR]

/-- The suffix operator is the transpose of the prefix operator for
the integral pairing. Both inputs are essentially bounded, so the
measurable product on the time triangle is integrable. -/
theorem integral_operator_mul_eq_backward (hT : 0 ≤ T) (f g : TimeLinf T) :
    (∫ t, K.operator hT f t * g t ∂volume.restrict (Ioc 0 T)) =
      ∫ s, f s * K.backwardOperator hT g s ∂volume.restrict (Ioc 0 T) := by
  let ν := volume.restrict (Ioc 0 T)
  let A : Set (ℝ × ℝ) := {z | z.1 < z.2}
  let H := fun z : ℝ × ℝ => K.kernel z * f z.1 * g z.2
  have hA : MeasurableSet A := (isOpen_lt continuous_fst continuous_snd).measurableSet
  have hH : IntegrableOn H A (ν.prod ν) := by
    have hm : AEStronglyMeasurable H (ν.prod ν) := (K.measurable_kernel.aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable f).comp_fst).mul (Lp.aestronglyMeasurable g).comp_snd
    refine Integrable.of_bound hm.restrict (K.bound * ‖f‖ * ‖g‖) ?_
    have hF : ∀ᵐ z ∂ν.prod ν, ‖f z.1‖ ≤ ‖f‖ :=
      Measure.quasiMeasurePreserving_fst.ae (ae_norm_le_norm_LpTop ν f)
    have hG : ∀ᵐ z ∂ν.prod ν, ‖g z.2‖ ≤ ‖g‖ :=
      Measure.quasiMeasurePreserving_snd.ae (ae_norm_le_norm_LpTop ν g)
    have hl : ∀ᵐ z ∂ν.prod ν, z.1 ∈ Ioc 0 T :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
    have hr : ∀ᵐ z ∂ν.prod ν, z.2 ∈ Ioc 0 T :=
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)
    filter_upwards [ae_restrict_of_ae hF, ae_restrict_of_ae hG, ae_restrict_of_ae hl,
      ae_restrict_of_ae hr, ae_restrict_mem hA] with z hf hg hzl hzr hz
    change ‖K.kernel z * f z.1 * g z.2‖ ≤ _
    rw [norm_mul, norm_mul, Real.norm_eq_abs (K.kernel z)]
    exact mul_le_mul
      (mul_le_mul (K.kernel_le z.1 z.2 hzl.1 hz hzr.2) hf (norm_nonneg _) K.bound_nonneg)
      hg (norm_nonneg _) (mul_nonneg K.bound_nonneg (norm_nonneg _))
  have hI := hH.integrable_indicator hA
  calc
    _ = ∫ t, (∫ s, A.indicator H (s,t) ∂ν) ∂ν := by
      apply integral_congr_ae
      filter_upwards [K.operator_ae_eq_applyFun hT f] with t ht
      change K.operator hT f t * g t = ∫ s, (Iio t).indicator (fun s => H (s,t)) s ∂ν
      rw [ht, integral_indicator measurableSet_Iio, applyFun]
      exact (integral_mul_const (g t) _).symm
    _ = ∫ s, (∫ t, A.indicator H (s,t) ∂ν) ∂ν := by
      rw [← integral_prod_symm _ hI, integral_prod _ hI]
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [K.backwardOperator_ae_eq hT g, ae_restrict_mem measurableSet_Ioc] with s hst hs
      change (∫ t, (Ioi s).indicator (fun t => H (s,t)) t ∂ν) = f s * K.backwardOperator hT g s
      rw [hst, integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi]
      have hSet : Ioi s ∩ Ioc 0 T = Ioc s T := by
        ext t
        exact ⟨fun ht => ⟨ht.1,ht.2.2⟩, fun ht => ⟨ht.1,⟨hs.1.trans ht.1,ht.2⟩⟩⟩
      rw [hSet, ← intervalIntegral.integral_of_le hs.2, ← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro t _
      dsimp only [H]
      ring

end BoundedVolterraKernel
end DufetelleMath.Analysis
