/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.ScalarVarianceOccupation
import LSV.ScalarOccupationDensitySlices

/-! Uniform ellipticity in the interior identifies the L² part of an
absorbed law at almost every time, independently of its boundary atoms. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 3200000

namespace LSV

/-- On any measurable spatial set where the variance is positive with
a uniform lower bound, divide its occupation density by the original
coefficient to recover the interior slices. -/
theorem scalar_interior_occupation_exists_L2_density
    (q : ℝ → ProbabilityMeasure ℝ) (hq : Continuous q)
    (a b : ℝ × ℝ → ℝ) (ha : Measurable a) (hb : Measurable b)
    (T A B c : ℝ) (hT : 0 < T) (hc : 0 < c)
    (J : Set ℝ) (hJ : MeasurableSet J)
    (hAB : ∀ t ∈ Icc 0 T, ∀ x, a (t,x) ∈ Icc 0 A ∧ |b (t,x)| ≤ B)
    (hcJ : ∀ t ∈ Ioc 0 T, ∀ x ∈ J, c ≤ a (t,x))
    (heq : HasScalarWeakEquationWithDrift q a b T) :
    let κ := volume.restrict (Ioc 0 T)
    let m := κ.prod (volume : Measure ℝ)
    ∃ p : ℝ × ℝ → ℝ, Measurable p ∧ (∀ z, 0 ≤ p z) ∧ MemLp p 2 m ∧
      (∀ z, z.2 ∉ J → p z = 0) ∧
      ∀ᵐ t ∂κ, (q t : Measure ℝ).restrict J =
        volume.withDensity (fun x => ENNReal.ofReal (p (t,x))) := by
  classical
  intro κ m
  let ρ := scalarCurveOccupation T q hq
  let S := (univ : Set ℝ) ×ˢ J
  have hS : MeasurableSet S := MeasurableSet.univ.prod hJ
  obtain ⟨f,hf,hf₀,hf₂,he⟩ :=
    scalar_variance_occupation_exists_L2_density q hq a b ha hb T A B hT hAB heq
  let W := S.indicator (fun z => (max c (a z))⁻¹)
  have hWm : Measurable W := ((measurable_const.max ha).inv).indicator hS
  have hW₀ (z : ℝ × ℝ) : 0 ≤ W z := by
    by_cases hz : z ∈ S
    · rw [show W z = (max c (a z))⁻¹ from indicator_of_mem hz _]
      exact inv_nonneg.mpr (hc.le.trans (le_max_left _ _))
    · rw [show W z = 0 from indicator_of_notMem hz _]
  have hWb (z : ℝ × ℝ) : ‖W z‖ ≤ c⁻¹ := by
    rw [Real.norm_of_nonneg (hW₀ z)]
    by_cases hz : z ∈ S
    · rw [show W z = (max c (a z))⁻¹ from indicator_of_mem hz _]
      exact inv_anti₀ hc (le_max_left _ _)
    · rw [show W z = 0 from indicator_of_notMem hz _]
      exact inv_nonneg.mpr hc.le
  let p := fun z => W z*f z
  have hp : Measurable p := hWm.mul hf
  have hp₀ (z : ℝ × ℝ) : 0 ≤ p z := mul_nonneg (hW₀ _) (hf₀ _)
  have hp₂ : MemLp p 2 m := hf₂.of_le_mul hp.aestronglyMeasurable (c := c⁻¹) (ae_of_all _ (fun z => by
    change ‖W z*f z‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hWb z) (norm_nonneg _)))
  have hpS (z : ℝ × ℝ) (hz : z.2 ∉ J) : p z = 0 := by
    have hz' : z ∉ S := fun h => hz h.2
    simp [p,W,indicator_of_notMem hz']
  have htime : ∀ᵐ z ∂ρ, z.1 ∈ Ioc 0 T := by
    change ∀ᵐ z ∂κ ⊗ₘ narrowContinuousKernel q hq, z.1 ∈ Ioc 0 T
    exact (Measure.ae_compProd_iff (measurableSet_Ioc.preimage measurable_fst)).mpr
      ((ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc).mono (fun _ ht => ae_of_all _ (fun _ => ht)))
  have hden : ρ.restrict S = m.withDensity (fun z => ENNReal.ofReal (p z)) := by
    have hmul : (fun z => ENNReal.ofReal (a z))*(fun z => ENNReal.ofReal (W z)) =ᵐ[ρ]
        S.indicator (1 : (ℝ × ℝ) → ℝ≥0∞) := by
      filter_upwards [htime] with z ht
      by_cases hz : z ∈ S
      · have ha' := hcJ z.1 ht z.2 hz.2
        simp only [Pi.mul_apply,W,indicator_of_mem hz,max_eq_right ha']
        rw [← ENNReal.ofReal_mul (hc.le.trans ha'),mul_inv_cancel₀ (ne_of_gt (hc.trans_le ha')),
          ENNReal.ofReal_one]
        rfl
      · simp only [Pi.mul_apply,W,indicator_of_notMem hz,ENNReal.ofReal_zero,mul_zero]
    have h₁ := withDensity_congr_ae (μ := ρ) hmul
    rw [withDensity_indicator_one hS,withDensity_mul ρ ha.ennreal_ofReal hWm.ennreal_ofReal,he] at h₁
    rw [← h₁,← withDensity_mul m hf.ennreal_ofReal hWm.ennreal_ofReal]
    congr 1
    funext z
    simp only [Pi.mul_apply,p]
    rw [← ENNReal.ofReal_mul (hf₀ z),mul_comm]
  let η := (narrowContinuousKernel q hq).restrict hJ
  let γ := (Kernel.const ℝ (volume : Measure ℝ)).withDensity (fun t x => ENNReal.ofReal (p (t,x)))
  have hγm : Measurable (Function.uncurry (fun t x => ENNReal.ofReal (p (t,x)))) := hp.ennreal_ofReal
  letI : IsSFiniteKernel γ := Kernel.IsSFiniteKernel.withDensity _ (fun _ _ => ENNReal.ofReal_ne_top)
  have hη : κ ⊗ₘ η = ρ.restrict S := by
    let j := fun (_ : ℝ) (x : ℝ) => J.indicator (fun _ => (1 : ℝ≥0∞)) x
    have hj : Measurable (Function.uncurry j) := (measurable_const.indicator hJ).comp measurable_snd
    have hk : (narrowContinuousKernel q hq).withDensity j = η := by
      ext t s hs
      rw [Kernel.withDensity_apply _ hj,Kernel.restrict_apply _ hJ]
      exact congrArg (fun m : Measure ℝ => m s) (withDensity_indicator_one hJ)
    letI : IsSFiniteKernel ((narrowContinuousKernel q hq).withDensity j) :=
      Kernel.IsSFiniteKernel.withDensity _ (fun t x => by
        by_cases hx : x ∈ J <;> simp [j,hx])
    rw [← hk,Measure.compProd_withDensity hj]
    change ρ.withDensity (Function.uncurry j) = ρ.restrict S
    rw [← withDensity_indicator_one hS]
    congr 1
    funext z
    change J.indicator (fun _ => (1 : ℝ≥0∞)) z.2 = S.indicator (1 : (ℝ × ℝ) → ℝ≥0∞) z
    by_cases hz : z.2 ∈ J
    · rw [indicator_of_mem hz,indicator_of_mem (show z ∈ S from ⟨mem_univ _,hz⟩)]
      rfl
    · rw [indicator_of_notMem hz,indicator_of_notMem (show z ∉ S from fun h => hz h.2)]
  have hγ : κ ⊗ₘ γ = m.withDensity (fun z => ENNReal.ofReal (p z)) := by
    dsimp only [γ]
    rw [Measure.compProd_withDensity hγm,Measure.compProd_const]
  have hEq := real_kernel_ae_eq_of_compProd_eq κ γ η (hγ.trans (hη.trans hden).symm)
  refine ⟨p,hp,hp₀,hp₂,hpS,?_⟩
  filter_upwards [hEq] with t ht
  change η t = volume.withDensity _
  rw [← ht,Kernel.withDensity_apply _ hγm]
  rfl

end LSV
