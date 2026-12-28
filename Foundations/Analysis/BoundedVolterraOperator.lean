/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.FactorialResolvent
import Foundations.Analysis.LpTopAnalytic
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Integral.Prod

/-! A bounded measurable Volterra kernel as a continuous operator on L∞. -/

open MeasureTheory Set Filter
open scoped ENNReal

set_option autoImplicit false

namespace DufetelleMath.Analysis

noncomputable abbrev TimeLinf (T : ℝ) := Lp ℝ ∞ (volume.restrict (Ioc 0 T))

/-- A measurable scalar Volterra kernel bounded on the time triangle. -/
structure BoundedVolterraKernel (T : ℝ) where
  kernel : ℝ × ℝ → ℝ
  measurable_kernel : Measurable kernel
  bound : ℝ
  bound_nonneg : 0 ≤ bound
  kernel_le (s t : ℝ) : 0 < s → s < t → t ≤ T → |kernel (s,t)| ≤ bound

namespace BoundedVolterraKernel

variable {T : ℝ} (K : BoundedVolterraKernel T)

private theorem abs_ae_le_norm (f : TimeLinf T) :
    ∀ᵐ s ∂volume.restrict (Ioc 0 T), |f s| ≤ ‖f‖ := by
  simpa only [Real.norm_eq_abs] using ae_norm_le_norm_LpTop (volume.restrict (Ioc 0 T)) f

/-- The raw time-prefix action of the kernel on a representative. -/
noncomputable def applyFun (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in Iio t, K.kernel (s,t) * f s ∂volume.restrict (Ioc 0 T)

private theorem applyFun_congr_ae {f g : ℝ → ℝ} (h : f =ᵐ[volume.restrict (Ioc 0 T)] g) (t : ℝ) :
    K.applyFun f t = K.applyFun g t := by
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae h] with s hs
  rw [hs]

private theorem measurable_applyFun (f : ℝ → ℝ) (hf : Measurable f) :
    Measurable (K.applyFun f) := by
  let A : Set (ℝ × ℝ) := {z | z.1 < z.2}
  let H := fun z : ℝ × ℝ => K.kernel z * f z.1
  have hA : MeasurableSet A := (isOpen_lt continuous_fst continuous_snd).measurableSet
  have hH : Measurable H := K.measurable_kernel.mul (hf.comp measurable_fst)
  have he : K.applyFun f = fun t => ∫ s, A.indicator H (s,t) ∂volume.restrict (Ioc 0 T) := by
    funext t
    change (∫ s in Iio t, H (s,t) ∂volume.restrict (Ioc 0 T)) =
      ∫ s, (Iio t).indicator (fun s => H (s,t)) s ∂volume.restrict (Ioc 0 T)
    exact (integral_indicator measurableSet_Iio).symm
  rw [he]
  exact (hH.indicator hA).stronglyMeasurable.integral_prod_left'.measurable

private theorem aestronglyMeasurable_applyFun (f : TimeLinf T) :
    AEStronglyMeasurable (K.applyFun f) (volume.restrict (Ioc 0 T)) := by
  let g := (Lp.aestronglyMeasurable f).mk f
  have hg : Measurable g := (Lp.aestronglyMeasurable f).stronglyMeasurable_mk.measurable
  have he : K.applyFun f = K.applyFun g :=
    funext (K.applyFun_congr_ae (Lp.aestronglyMeasurable f).ae_eq_mk)
  rw [he]
  exact (K.measurable_applyFun g hg).aestronglyMeasurable

private theorem integrable_slice (f : TimeLinf T) {t : ℝ} (ht : t ∈ Ioc 0 T) :
    IntegrableOn (fun s => K.kernel (s,t) * f s) (Iio t) (volume.restrict (Ioc 0 T)) := by
  have hm : Measurable (fun s => K.kernel (s,t)) :=
    K.measurable_kernel.comp (measurable_id.prodMk measurable_const)
  refine Integrable.of_bound (hm.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f).restrict)
    (K.bound * ‖f‖) ?_
  filter_upwards [ae_restrict_mem measurableSet_Iio,
    ae_restrict_of_ae (ae_restrict_mem measurableSet_Ioc),
    ae_restrict_of_ae (abs_ae_le_norm f)] with s hst hs hf
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul (K.kernel_le s t hs.1 hst ht.2) hf (abs_nonneg _) K.bound_nonneg

private theorem kernel_prefix_restrict {t : ℝ} (ht : t ∈ Ioc 0 T) :
    (volume.restrict (Ioc 0 T)).restrict (Iio t) = volume.restrict (Ioo 0 t) := by
  rw [Measure.restrict_restrict measurableSet_Iio]
  congr 1
  ext s
  exact ⟨fun h => ⟨h.2.1,h.1⟩, fun h => ⟨h.2,⟨h.1,h.2.le.trans ht.2⟩⟩⟩

/-- The slice of the kernel against an essentially bounded input is
integrable on each maturity prefix. -/
theorem intervalIntegrable_slice {f : TimeLinf T} {g : ℝ → ℝ}
    (h : (f : ℝ → ℝ) =ᵐ[volume.restrict (Ioc 0 T)] g) {t : ℝ} (ht : t ∈ Ioc 0 T) :
    IntervalIntegrable (fun s => K.kernel (s,t) * g s) volume 0 t := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1.le]
  have hI := K.integrable_slice f ht
  change Integrable _ ((volume.restrict (Ioc 0 T)).restrict (Iio t)) at hI
  rw [kernel_prefix_restrict ht] at hI
  refine hI.congr ?_
  have hμ : volume.restrict (Ioo 0 t) ≤ volume.restrict (Ioc 0 T) :=
    Measure.restrict_mono (Ioo_subset_Ioc_self.trans (Ioc_subset_Ioc_right ht.2)) le_rfl
  filter_upwards [h.filter_mono (ae_mono hμ)] with s hs
  rw [hs]

/-- On a maturity included in the horizon the raw action is the
usual interval integral. -/
theorem applyFun_eq_intervalIntegral (f : ℝ → ℝ) {t : ℝ} (ht : t ∈ Ioc 0 T) :
    K.applyFun f t = ∫ s in 0..t, K.kernel (s,t) * f s := by
  rw [applyFun, kernel_prefix_restrict ht, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le ht.1.le]

private theorem abs_applyFun_le (f : TimeLinf T) {t : ℝ} (ht : t ∈ Ioc 0 T) :
    |K.applyFun f t| ≤ (K.bound * t) * ‖f‖ := by
  let ν := (volume.restrict (Ioc 0 T)).restrict (Iio t)
  have hB : ∀ᵐ s ∂ν, |K.kernel (s,t) * f s| ≤ K.bound * ‖f‖ := by
    filter_upwards [ae_restrict_mem measurableSet_Iio,
      ae_restrict_of_ae (ae_restrict_mem measurableSet_Ioc),
      ae_restrict_of_ae (abs_ae_le_norm f)] with s hst hs hf
    rw [abs_mul]
    exact mul_le_mul (K.kernel_le s t hs.1 hst ht.2) hf (abs_nonneg _) K.bound_nonneg
  have hI := K.integrable_slice f ht
  change |∫ s, K.kernel (s,t) * f s ∂ν| ≤ _
  calc
    _ ≤ ∫ s, |K.kernel (s,t) * f s| ∂ν := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ := ν) (fun s => K.kernel (s,t) * f s)
    _ ≤ ∫ _ : ℝ, K.bound * ‖f‖ ∂ν := integral_mono_ae hI.abs (integrable_const _) hB
    _ = _ := by
      rw [show ν = volume.restrict (Ioo 0 t) from kernel_prefix_restrict ht,
        ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.1.le,
        intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      ring

private theorem memLp_applyFun (f : TimeLinf T) : MemLp (K.applyFun f) ∞ (volume.restrict (Ioc 0 T)) := by
  refine MemLp.of_bound (K.aestronglyMeasurable_applyFun f) (K.bound * T * ‖f‖) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  rw [Real.norm_eq_abs]
  exact (K.abs_applyFun_le f ht).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ht.2 K.bound_nonneg) (norm_nonneg _))

private noncomputable def linear : TimeLinf T →ₗ[ℝ] TimeLinf T where
  toFun := fun f => (K.memLp_applyFun f).toLp (K.applyFun f)
  map_add' := by
    intro f g
    apply Lp.ext
    have e₁ := (K.memLp_applyFun (f+g)).coeFn_toLp
    have e₂ := Lp.coeFn_add ((K.memLp_applyFun f).toLp (K.applyFun f))
      ((K.memLp_applyFun g).toLp (K.applyFun g))
    filter_upwards [e₁, e₂, (K.memLp_applyFun f).coeFn_toLp, (K.memLp_applyFun g).coeFn_toLp,
      ae_restrict_mem measurableSet_Ioc] with t ht₁ ht₂ htf htg ht
    rw [ht₁, ht₂, Pi.add_apply, htf, htg, K.applyFun_congr_ae (Lp.coeFn_add f g) t]
    unfold applyFun
    simp_rw [Pi.add_apply, mul_add]
    exact integral_add (f := fun s => K.kernel (s,t) * f s) (g := fun s => K.kernel (s,t) * g s)
      (K.integrable_slice f ht) (K.integrable_slice g ht)
  map_smul' := by
    intro c f
    apply Lp.ext
    have e₁ := (K.memLp_applyFun (c • f)).coeFn_toLp
    have e₂ := Lp.coeFn_smul c ((K.memLp_applyFun f).toLp (K.applyFun f))
    filter_upwards [e₁, e₂, (K.memLp_applyFun f).coeFn_toLp] with t ht₁ ht₂ htf
    simp only [RingHom.id_apply]
    rw [ht₁, ht₂, Pi.smul_apply, htf, K.applyFun_congr_ae (Lp.coeFn_smul c f) t]
    unfold applyFun
    simp only [Pi.smul_apply, smul_eq_mul]
    simp_rw [show ∀ s : ℝ, K.kernel (s,t) * (c * f s) = c * (K.kernel (s,t) * f s) from fun s => by ring,
      integral_const_mul]

/-- Integration against the Volterra kernel on the time horizon. -/
noncomputable def operator (hT : 0 ≤ T) : TimeLinf T →L[ℝ] TimeLinf T :=
  K.linear.mkContinuous (K.bound * T) fun f => by
    have hNonneg : 0 ≤ K.bound * T * ‖f‖ := mul_nonneg (mul_nonneg K.bound_nonneg hT) (norm_nonneg _)
    have h := Lp.norm_le_of_ae_bound (f := K.linear f) hNonneg ?_
    · simpa only [ENNReal.toReal_top, inv_zero, Real.rpow_zero, one_mul] using h
    · filter_upwards [(K.memLp_applyFun f).coeFn_toLp, ae_restrict_mem measurableSet_Ioc] with t he ht
      change ‖((K.memLp_applyFun f).toLp _) t‖ ≤ _
      rw [he, Real.norm_eq_abs]
      exact (K.abs_applyFun_le f ht).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left ht.2 K.bound_nonneg) (norm_nonneg _))

theorem operator_ae_eq_applyFun (hT : 0 ≤ T) (f : TimeLinf T) :
    (K.operator hT f : ℝ → ℝ) =ᵐ[volume.restrict (Ioc 0 T)] K.applyFun f :=
  (K.memLp_applyFun f).coeFn_toLp

private theorem abs_applyFun_le_pow (f : TimeLinf T) {t : ℝ} (ht : t ∈ Ioc 0 T)
    {M : ℝ} (n : ℕ)
    (hBound : ∀ᵐ s ∂volume.restrict (Ioc 0 T), |f s| ≤ M * s^n) :
    |K.applyFun f t| ≤ (K.bound * M) * (t^(n+1)/(n+1)) := by
  let ν := (volume.restrict (Ioc 0 T)).restrict (Iio t)
  let B := fun s : ℝ => K.bound * M * s^n
  have hB : ∀ᵐ s ∂ν, |K.kernel (s,t) * f s| ≤ B s := by
    filter_upwards [ae_restrict_mem measurableSet_Iio, ae_restrict_of_ae (ae_restrict_mem measurableSet_Ioc),
      ae_restrict_of_ae hBound] with s hst hs hf
    rw [abs_mul]
    exact (mul_le_mul (K.kernel_le s t hs.1 hst ht.2) hf (abs_nonneg _) K.bound_nonneg).trans_eq
      (by dsimp only [B]; ring)
  have hI := K.integrable_slice f ht
  have hBInt : Integrable B ν := by
    rw [show ν = volume.restrict (Ioo 0 t) from kernel_prefix_restrict ht]
    change IntegrableOn B (Ioo 0 t) volume
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1.le).mp
      ((show Continuous B from by unfold B; fun_prop).intervalIntegrable _ _)
  change |∫ s, K.kernel (s,t) * f s ∂ν| ≤ _
  calc
    _ ≤ ∫ s, |K.kernel (s,t) * f s| ∂ν := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ := ν) (fun s => K.kernel (s,t) * f s)
    _ ≤ ∫ s, B s ∂ν := integral_mono_ae hI.abs hBInt hB
    _ = _ := by
      rw [show ν = volume.restrict (Ioo 0 t) from kernel_prefix_restrict ht,
        ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.1.le]
      dsimp only [B]
      rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero n), sub_zero]

/-- Iterating the bounded Volterra action from the left gives the
factorial bound at each maturity, almost everywhere. -/
theorem abs_operator_pow_ae_le (hT : 0 ≤ T) (f : TimeLinf T) (n : ℕ) :
    ∀ᵐ t ∂volume.restrict (Ioc 0 T),
      |((K.operator hT)^n : TimeLinf T →L[ℝ] TimeLinf T) f t| ≤
        (K.bound * t)^n / (Nat.factorial n : ℝ) * ‖f‖ := by
  induction n with
  | zero =>
    simpa only [pow_zero, one_apply_eq_self, Nat.factorial_zero,
      Nat.cast_one, div_one, one_mul] using abs_ae_le_norm f
  | succ n ih =>
    let g := ((K.operator hT)^n : TimeLinf T →L[ℝ] TimeLinf T) f
    let M := K.bound^n / (Nat.factorial n : ℝ) * ‖f‖
    have hBound : ∀ᵐ s ∂volume.restrict (Ioc 0 T), |g s| ≤ M * s^n := by
      refine ih.mono fun s hs => hs.trans_eq ?_
      dsimp only [M]
      rw [mul_pow]
      ring
    rw [pow_succ', mul_apply_eq_comp]
    change ∀ᵐ t ∂volume.restrict (Ioc 0 T), |(K.operator hT g) t| ≤ _
    filter_upwards [K.operator_ae_eq_applyFun hT g, ae_restrict_mem measurableSet_Ioc] with t he ht
    rw [he]
    refine (K.abs_applyFun_le_pow g ht n hBound).trans_eq ?_
    dsimp only [M]
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_pow, pow_succ' K.bound]
    field_simp [show (Nat.factorial n : ℝ) ≠ 0 by positivity,
      show (n : ℝ) + 1 ≠ 0 by positivity]

/-- Operator norm factorial bound on the full horizon. This controls the
Volterra resolvent without a short-time restriction. -/
theorem norm_operator_pow_le (hT : 0 ≤ T) (n : ℕ) :
    ‖(K.operator hT)^n‖ ≤ (K.bound * T)^n / (Nat.factorial n : ℝ) := by
  let M := (K.bound * T)^n / (Nat.factorial n : ℝ)
  have hM : 0 ≤ M := div_nonneg (pow_nonneg (mul_nonneg K.bound_nonneg hT) _) (by positivity)
  refine ContinuousLinearMap.opNorm_le_bound ((K.operator hT)^n) hM ?_
  intro f
  have hF : ∀ᵐ t ∂volume.restrict (Ioc 0 T), ‖((K.operator hT)^n) f t‖ ≤ M * ‖f‖ := by
    filter_upwards [K.abs_operator_pow_ae_le hT f n, ae_restrict_mem measurableSet_Ioc] with t ht ht'
    rw [Real.norm_eq_abs]
    exact ht.trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (mul_nonneg K.bound_nonneg ht'.1.le)
          (mul_le_mul_of_nonneg_left ht'.2 K.bound_nonneg) _) (by positivity)) (norm_nonneg _))
  have h := Lp.norm_le_of_ae_bound (f := ((K.operator hT)^n) f) (mul_nonneg hM (norm_nonneg _)) hF
  simpa only [ENNReal.toReal_top, inv_zero, Real.rpow_zero, one_mul] using h

/-- The normalized Volterra operator has a resolvent on the entire
horizon. Its inverse is bounded by the exponential of the kernel budget
times the horizon. -/
theorem exists_resolvent (hT : 0 ≤ T) :
    ∃ S : TimeLinf T →L[ℝ] TimeLinf T,
      (1+K.operator hT)*S = 1 ∧ S*(1+K.operator hT) = 1 ∧ ‖S‖ ≤ Real.exp (K.bound*T) :=
  exists_resolvent_of_factorial_bound (K.operator hT) (K.bound*T) (K.norm_operator_pow_le hT)

end BoundedVolterraKernel
end DufetelleMath.Analysis
