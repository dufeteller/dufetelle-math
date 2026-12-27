/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.ScalarOccupationWithDrift

/-! The variance-weighted occupation has an L² density even when the
unweighted occupation charges absorbing endpoints. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology BoundedContinuousFunction CompactlySupported
set_option autoImplicit false
set_option maxHeartbeats 4200000

namespace LSV

/-- Spatial smoothing of a bounded weighted curve converges against
compact continuous tests, with the coefficient kept in the original
measure. The coefficient may be Borel. -/
theorem scalar_mollified_weighted_occupation_test_tendsto
    (T : ℝ) (q : ℝ → ProbabilityMeasure ℝ) (hq : Continuous q)
    (a : ℝ × ℝ → ℝ) (ha : Measurable a) (A : ℝ) (hA : 0 ≤ A)
    (hab : ∀ t ∈ Ioc 0 T, ∀ x, 0 ≤ a (t,x) ∧ a (t,x) ≤ A)
    (φ : C_c(ℝ × ℝ,ℝ)) :
    let κ := volume.restrict (Ioc 0 T)
    let m := κ.prod (volume : Measure ℝ)
    let ρ := scalarCurveOccupation T q hq
    let V := fun n (z : ℝ × ℝ) => scalarMollifiedLawFlux n (q z.1) (fun x => a (z.1,x)) z.2
    Tendsto (fun n => ∫ z,V n z*φ z ∂m) atTop
      (𝓝 (∫ z,φ z ∂ρ.withDensity (fun z => ENNReal.ofReal (a z)))) := by
  intro κ m ρ V
  have haρ : ∀ᵐ z ∂ρ, 0 ≤ a z ∧ a z ≤ A := by
    change ∀ᵐ z ∂κ ⊗ₘ narrowContinuousKernel q hq, 0 ≤ a z ∧ a z ≤ A
    apply (Measure.ae_compProd_iff (measurableSet_le measurable_const ha |>.inter
      (measurableSet_le ha measurable_const))).mpr
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with t ht
    exact ae_of_all _ (hab t ht)
  let F := φ.toBoundedContinuousFunction
  have hi : Integrable (fun z => a z*φ z) ρ := by
    apply (integrable_const (A*‖F‖)).mono' (ha.mul φ.continuous.measurable).aestronglyMeasurable
    filter_upwards [haρ] with z hz
    change ‖a z*φ z‖ ≤ _
    rw [norm_mul,Real.norm_of_nonneg hz.1]
    exact mul_le_mul hz.2 (F.norm_coe_le_norm z) (norm_nonneg _) hA
  rw [integral_withDensity_ofReal _ _ ha.aemeasurable (haρ.mono (fun _ hz => hz.1))]
  have hcomp : (∫ z, a z*φ z ∂ρ) = ∫ t, (∫ x, a (t,x)*φ (t,x) ∂(q t : Measure ℝ)) ∂κ :=
    Measure.integral_compProd hi
  rw [hcomp]
  have hVm (n : ℕ) : Measurable (V n) :=
    scalarMeasureConvolution_joint_measurable q hq _ (entropyScalarKernel_smooth n).continuous.measurable a ha
  have hVbound (n : ℕ) : ∀ᵐ z ∂m, |V n z| ≤ A*scalarMollifiedLaw n (q z.1) z.2 := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae
      (ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioc (a := 0) (b := T)))] with z hz
    have hh := scalarMollifiedLawFlux_sandwich n (q z.1) (fun x => a (z.1,x))
      (ha.comp (measurable_const.prodMk measurable_id)) 0 A le_rfl (hab z.1 hz) z.2
    rw [abs_of_nonneg (by simpa only [V,zero_mul] using hh.1)]
    exact hh.2
  have hVi (n : ℕ) : Integrable (fun z => V n z*φ z) m := by
    apply ((scalarMollifiedLaw_spacetime_integrable q hq T n).const_mul (A*‖F‖)).mono'
      ((hVm n).mul φ.continuous.measurable).aestronglyMeasurable
    filter_upwards [hVbound n] with z hz
    change ‖V n z*φ z‖ ≤ _
    rw [norm_mul,Real.norm_eq_abs]
    exact (mul_le_mul hz (F.norm_coe_le_norm z) (norm_nonneg _) (by
      exact mul_nonneg hA (scalarMollifiedLaw_nonnegative n _ _))).trans_eq (by ring)
  have hseq (n : ℕ) : (∫ z, V n z*φ z ∂m) =
      ∫ t, (∫ x, V n (t,x)*φ (t,x)) ∂κ := integral_prod _ (hVi n)
  simp_rw [hseq]
  apply tendsto_integral_of_dominated_convergence (fun _ => A*‖F‖)
  · exact fun n => (hVi n).integral_prod_left.aestronglyMeasurable
  · exact integrable_const _
  · intro n
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with t ht
    let ψ : ℝ →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup (fun x => φ (t,x))
      (φ.continuous.comp (continuous_const.prodMk continuous_id)) ‖F‖ (fun x => F.norm_coe_le_norm (t,x))
    have hψ : HasCompactSupport (fun x => φ (t,x)) := by
      apply HasCompactSupport.intro (φ.hasCompactSupport.image continuous_snd)
      intro x hx
      exact Function.notMem_support.mp (fun h => hx ⟨(t,x),subset_closure h,rfl⟩)
    have hψnorm : ‖ψ‖ ≤ ‖F‖ :=
      (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr (fun x => F.norm_coe_le_norm (t,x))
    have hma : Measurable (fun x => a (t,x)) := ha.comp (measurable_const.prodMk measurable_id)
    have haB (x : ℝ) : |a (t,x)| ≤ A := by rw [abs_of_nonneg (hab t ht x).1]; exact (hab t ht x).2
    change ‖∫ x,scalarMollifiedLawFlux n (q t) (fun y => a (t,y)) x * ψ x‖ ≤ _
    rw [scalarMollifiedLawFlux_test_duality n (q t) _ ψ hma A haB ψ.continuous hψ]
    simp_rw [← scalarMollifiedTest_eq_entropyScalarMollify n ψ]
    have hn := norm_integral_le_of_norm_le_const (μ := (q t : Measure ℝ))
      (f := fun x => a (t,x)*scalarMollifiedTest n ψ x)
      (ae_of_all _ (fun x => by
        rw [norm_mul,Real.norm_of_nonneg (hab t ht x).1,Real.norm_eq_abs]
        exact mul_le_mul (hab t ht x).2 ((scalarMollifiedTest_bound n ψ x).trans hψnorm) (abs_nonneg _) hA))
    simpa only [probReal_univ,mul_one] using hn
  · filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with t ht
    let ψ : ℝ →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup (fun x => φ (t,x))
      (φ.continuous.comp (continuous_const.prodMk continuous_id)) ‖F‖ (fun x => F.norm_coe_le_norm (t,x))
    have hψ : HasCompactSupport (fun x => φ (t,x)) := by
      apply HasCompactSupport.intro (φ.hasCompactSupport.image continuous_snd)
      intro x hx
      exact Function.notMem_support.mp (fun h => hx ⟨(t,x),subset_closure h,rfl⟩)
    have hψnorm : ‖ψ‖ ≤ ‖F‖ :=
      (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr (fun x => F.norm_coe_le_norm (t,x))
    have hma : Measurable (fun x => a (t,x)) := ha.comp (measurable_const.prodMk measurable_id)
    have haB (x : ℝ) : |a (t,x)| ≤ A := by rw [abs_of_nonneg (hab t ht x).1]; exact (hab t ht x).2
    change Tendsto (fun n => ∫ x,scalarMollifiedLawFlux n (q t) (fun y => a (t,y)) x * ψ x) atTop
      (𝓝 (∫ x,a (t,x)*ψ x ∂(q t : Measure ℝ)))
    have hh (n : ℕ) : (∫ x,scalarMollifiedLawFlux n (q t) (fun y => a (t,y)) x * ψ x) =
        ∫ x,a (t,x)*scalarMollifiedTest n ψ x ∂(q t : Measure ℝ) := by
      rw [scalarMollifiedLawFlux_test_duality n (q t) _ ψ hma A haB ψ.continuous hψ]
      simp_rw [← scalarMollifiedTest_eq_entropyScalarMollify n ψ]
    simp_rw [hh]
    apply tendsto_integral_of_dominated_convergence (fun _ => A*‖F‖)
    · intro n
      exact (hma.mul (scalarMollifiedTestBCF n ψ).continuous.measurable).aestronglyMeasurable
    · exact integrable_const _
    · intro n
      exact ae_of_all _ (fun x => by
        rw [norm_mul,Real.norm_of_nonneg (hab t ht x).1, Real.norm_eq_abs]
        exact mul_le_mul (hab t ht x).2 ((scalarMollifiedTest_bound n ψ x).trans hψnorm) (abs_nonneg _) hA)
    · exact ae_of_all _ (fun x => (scalarMollifiedTest_tendsto ψ x).const_mul _)

/-- The variance-weighted occupation of a scalar probability curve has
an L² density under bounded nonnegative variance and bounded Borel drift. -/
theorem scalar_variance_occupation_exists_L2_density
    (q : ℝ → ProbabilityMeasure ℝ) (hq : Continuous q)
    (a b : ℝ × ℝ → ℝ) (ha : Measurable a) (hb : Measurable b)
    (T A B : ℝ) (hT : 0 < T)
    (hAB : ∀ t ∈ Icc 0 T, ∀ x, a (t,x) ∈ Icc 0 A ∧ |b (t,x)| ≤ B)
    (heq : HasScalarWeakEquationWithDrift q a b T) :
    let m := (volume.restrict (Ioc 0 T)).prod (volume : Measure ℝ)
    let ρ := scalarCurveOccupation T q hq
    ∃ p : ℝ × ℝ → ℝ, Measurable p ∧ (∀ z, 0 ≤ p z) ∧ MemLp p 2 m ∧
      ρ.withDensity (fun z => ENNReal.ofReal (a z)) = m.withDensity (fun z => ENNReal.ofReal (p z)) := by
  intro m ρ
  let V := fun n (z : ℝ × ℝ) => scalarMollifiedLawFlux n (q z.1) (fun x => a (z.1,x)) z.2
  let P := fun n (z : ℝ × ℝ) => scalarMollifiedLaw n (q z.1) z.2
  let ρa := ρ.withDensity (fun z => ENNReal.ofReal (a z))
  have hA : 0 ≤ A := (hAB 0 ⟨le_rfl,hT.le⟩ 0).1.1.trans (hAB 0 ⟨le_rfl,hT.le⟩ 0).1.2
  have htime : ∀ᵐ t ∂volume.restrict (Ioc 0 T), t ∈ Ioc 0 T := ae_restrict_mem measurableSet_Ioc
  have haρ : ∀ᵐ z ∂ρ, a z ≤ A := by
    change ∀ᵐ z ∂(volume.restrict (Ioc 0 T)) ⊗ₘ narrowContinuousKernel q hq, a z ≤ A
    apply (Measure.ae_compProd_iff (measurableSet_le ha measurable_const)).mpr
    filter_upwards [htime] with t ht
    exact ae_of_all _ (fun x => (hAB t (Ioc_subset_Icc_self ht) x).1.2)
  have hc : ρa ≤ ENNReal.ofReal A • ρ := by
    rw [← withDensity_const]
    exact withDensity_mono (haρ.mono (fun _ hz => ENNReal.ofReal_le_ofReal hz))
  letI : IsFiniteMeasure ρa := ⟨(hc univ).trans_lt (by
    simp only [Measure.smul_apply,smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _))⟩
  have hv (n : ℕ) : Measurable (V n) :=
    scalarMeasureConvolution_joint_measurable q hq _ (entropyScalarKernel_smooth n).continuous.measurable a ha
  have hs (n : ℕ) : ∀ᵐ z ∂m, 0 ≤ V n z ∧ V n z ≤ A*P n z := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae htime] with z hz
    simpa only [V,P,zero_mul] using
      scalarMollifiedLawFlux_sandwich n (q z.1) (fun x => a (z.1,x))
        (ha.comp (measurable_const.prodMk measurable_id)) 0 A le_rfl
        (fun x => (hAB z.1 (Ioc_subset_Icc_self hz) x).1) z.2
  have hlp (n : ℕ) : MemLp (V n) 2 m :=
    (scalarMollifiedLaw_spacetime_memLp_two q hq T n).of_le_mul (hv n).aestronglyMeasurable
      (c := A) ((hs n).mono (fun z hz => by
        rw [Real.norm_of_nonneg hz.1,Real.norm_of_nonneg (scalarMollifiedLaw_nonnegative n _ _)]
        exact hz.2))
  have hbound (n : ℕ) : (∫ z,(V n z)^2 ∂m) ≤ A*(1/2+(2*A+2*B)*T) := by
    obtain ⟨hi,hb⟩ := scalar_measure_mollified_variance_flux_pairing_bound q hq a b ha hb T A B hT hAB heq n
    calc
      _ ≤ ∫ z,A*(V n z*P n z) ∂m := by
        apply integral_mono_ae (hlp n).integrable_sq (hi.const_mul A)
        filter_upwards [hs n] with z hz
        nlinarith only [mul_le_mul_of_nonneg_left hz.2 hz.1]
      _ ≤ _ := by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hb hA
  obtain ⟨p,hp,hp₂,hp₀,he,_⟩ := exists_nonnegative_l2_density_of_uniform_l2_test_limit ρa m V hlp
    (A*(1/2+(2*A+2*B)*T)) hbound
    (scalar_mollified_weighted_occupation_test_tendsto T q hq a ha A hA
      (fun t ht x => (hAB t (Ioc_subset_Icc_self ht) x).1))
  exact ⟨p,hp,hp₀,hp₂,he⟩

end LSV
