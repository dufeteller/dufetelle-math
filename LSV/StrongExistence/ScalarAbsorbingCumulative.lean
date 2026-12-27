/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.ScalarVarianceOccupation
import Mathlib.Analysis.Calculus.BumpFunction.Basic

/-! The cumulative distributions of absorbed laws satisfy a divergence
equation on the interval. Its weak form has no boundary term. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology Interval ContDiff
set_option autoImplicit false
set_option maxHeartbeats 4200000

namespace LSV

/-- Pairing the left cumulative distribution over the absorbing interval
is equivalent to pairing the law with the right primitive of the test. -/
theorem integral_leftDistribution_eq_rightPrimitive
    (μ : ProbabilityMeasure ℝ) {l r : ℝ} (hlr : l ≤ r)
    (hμ : ∀ᵐ y ∂(μ : Measure ℝ), y ∈ Icc l r)
    (ψ : ℝ → ℝ) (hψ : Continuous ψ) :
    (∫ x in Ioc l r, (μ : Measure ℝ).real (Iio x)*ψ x) =
      ∫ y, (∫ x in y..r, ψ x) ∂(μ : Measure ℝ) := by
  let m := (volume : Measure ℝ).restrict (Ioc l r)
  let F := fun w : ℝ × ℝ => if w.2 < w.1 then ψ w.1 else 0
  have hm : Measurable F :=
    (hψ.measurable.comp measurable_fst).ite (measurableSet_lt measurable_snd measurable_fst) measurable_const
  have hψi : Integrable ψ m := hψ.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hi : Integrable F (m.prod (μ : Measure ℝ)) := by
    refine (hψi.norm.comp_fst (μ : Measure ℝ)).mono' hm.aestronglyMeasurable ?_
    apply ae_of_all
    intro w
    change ‖F w‖ ≤ ‖ψ w.1‖
    simp only [F]
    split <;> simp
  calc
    _ = ∫ x, (∫ y,F (x,y) ∂(μ : Measure ℝ)) ∂m := by
      apply integral_congr_ae
      apply ae_of_all
      intro x
      have he : (fun y => F (x,y)) = (Iio x).indicator (fun _ => ψ x) := rfl
      change _ = ∫ y,F (x,y) ∂(μ : Measure ℝ)
      rw [he,integral_indicator measurableSet_Iio,setIntegral_const,smul_eq_mul]
    _ = ∫ y, (∫ x,F (x,y) ∂m) ∂(μ : Measure ℝ) := integral_integral_swap hi
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [hμ] with y hy
      have he : (fun x => F (x,y)) = (Ioi y).indicator ψ := rfl
      change (∫ x in Ioc l r,F (x,y)) = _
      have hset : Ioc l r ∩ Ioi y = Ioc y r := by
        ext x
        simp only [mem_inter_iff,mem_Ioc,mem_Ioi]
        exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨hy.1.trans_lt h.1,h.2⟩,h.1⟩⟩
      rw [he,setIntegral_indicator measurableSet_Ioi,intervalIntegral.integral_of_le hy.2,hset]

/-- A compact smooth test that agrees locally with the right primitive
of a smooth function throughout the closed interval. -/
theorem exists_compact_rightPrimitive_test (l r : ℝ)
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
      ∀ x ∈ Icc l r, φ x = (∫ y in x..r, ψ y) ∧
        deriv φ x = -ψ x ∧ deriv (deriv φ) x = -deriv ψ x := by
  let g := fun x => ∫ y in x..r, ψ y
  have hd (x : ℝ) : HasDerivAt g (-ψ x) x :=
    intervalIntegral.integral_hasDerivAt_left
      (hψ.continuous.intervalIntegrable x r) hψ.continuous.stronglyMeasurable.stronglyMeasurableAtFilter
      hψ.continuous.continuousAt
  have hgd : deriv g = fun x => -ψ x := funext (fun x => (hd x).deriv)
  have hg : ContDiff ℝ ∞ g := by
    rw [contDiff_infty_iff_deriv,hgd]
    exact ⟨fun x => (hd x).differentiableAt,hψ.neg⟩
  let R := |l|+|r|+1
  let θ : ContDiffBump (0 : ℝ) :=
    { rIn := R, rOut := R+1, rIn_pos := by dsimp [R]; positivity, rIn_lt_rOut := by linarith }
  let φ := fun x => θ x*g x
  refine ⟨φ,θ.contDiff.mul hg,θ.hasCompactSupport.mul_right,?_⟩
  intro x hx
  have hxR : x ∈ Metric.ball (0 : ℝ) R := by
    rw [Metric.mem_ball, Real.dist_eq,sub_zero]
    have h₁ := (neg_abs_le l).trans hx.1
    have h₂ := hx.2.trans (le_abs_self r)
    exact (abs_le.mpr ⟨by linarith only [h₁,abs_nonneg r],by linarith only [h₂,abs_nonneg l]⟩ :
      |x| ≤ |l|+|r|).trans_lt (by dsimp [R]; linarith)
  have he : φ =ᶠ[𝓝 x] g := (θ.eventuallyEq_one_of_mem_ball hxR).mono (fun y hy => by
    change θ y*g y = g y
    rw [hy]
    exact one_mul _)
  refine ⟨he.eq_of_nhds,he.deriv_eq.trans (hd x).deriv,?_⟩
  rw [he.deriv.deriv_eq,hgd]
  exact ((hψ.differentiable (by simp) x).hasDerivAt.neg).deriv

/-- Difference of the cumulative laws of two absorptions on the same
compact interval. Derivatives of the test can be nonzero at the boundary;
the coefficients of the absorbed equations vanish there. -/
theorem scalar_absorbing_cumulative_test
    (q p : ℝ → ProbabilityMeasure ℝ) (a b : ℝ × ℝ → ℝ)
    {T l r : ℝ} (hlr : l ≤ r)
    (hq : ∀ t ∈ Icc 0 T, ∀ᵐ x ∂(q t : Measure ℝ), x ∈ Icc l r)
    (hp : ∀ t ∈ Icc 0 T, ∀ᵐ x ∂(p t : Measure ℝ), x ∈ Icc l r)
    (hae : ∀ t, a (t,l)=0 ∧ a (t,r)=0 ∧ b (t,l)=0 ∧ b (t,r)=0)
    (hEq : HasScalarWeakEquationWithDrift q a b T)
    (hEp : HasScalarWeakEquationWithDrift p a b T)
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (ha : Measurable a) (hb : Measurable b)
    (A B : ℝ) (hbd : ∀ t ∈ Icc 0 T, ∀ x ∈ Icc l r, |a (t,x)| ≤ A ∧ |b (t,x)| ≤ B)
    (hqC : Continuous q) (hpC : Continuous p)
    (t : ℝ) (ht : t ∈ Icc 0 T) :
    let F := fun u x => (q u : Measure ℝ).real (Iio x) - (p u : Measure ℝ).real (Iio x)
    let G := fun u x => a (u,x)/2*deriv ψ x+b (u,x)*ψ x
    (∫ x in Ioc l r,F t x*ψ x) - (∫ x in Ioc l r,F 0 x*ψ x) =
      ∫ u in 0..t, (∫ x in Ioo l r,G u x ∂(p u : Measure ℝ)) -
        (∫ x in Ioo l r,G u x ∂(q u : Measure ℝ)) := by
  intro F G
  obtain ⟨φ,hφ,hφc,hφE⟩ := exists_compact_rightPrimitive_test l r ψ hψ
  let κ := volume.restrict (Ioc l r)
  have h₀ : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl,ht.1.trans ht.2⟩
  have hdψ : Continuous (deriv ψ) := hψ.continuous_deriv (by simp)
  have hψb := ((isCompact_Icc (a := l) (b := r)).image hψ.continuous).isBounded.exists_norm_le
  have hdb := ((isCompact_Icc (a := l) (b := r)).image hdψ).isBounded.exists_norm_le
  obtain ⟨C,hC⟩ := hψb
  obtain ⟨D,hD⟩ := hdb
  have hPair (m : ProbabilityMeasure ℝ) (hm : ∀ᵐ x ∂(m : Measure ℝ), x ∈ Icc l r) :
      (∫ x in Ioc l r,(m : Measure ℝ).real (Iio x)*ψ x) = ∫ x,φ x ∂(m : Measure ℝ) := by
    rw [integral_leftDistribution_eq_rightPrimitive m hlr hm ψ hψ.continuous]
    exact integral_congr_ae (hm.mono (fun x hx => (hφE x hx).1.symm))
  have hCum (m : ProbabilityMeasure ℝ) :
      Integrable (fun x => (m : Measure ℝ).real (Iio x)*ψ x) κ := by
    have hm₀ : Monotone (fun x => (m : Measure ℝ) (Iio x)) :=
      fun x y hxy => measure_mono (Iio_subset_Iio hxy)
    have hm : Measurable (fun x => (m : Measure ℝ).real (Iio x)) := hm₀.measurable.ennreal_toReal
    refine (integrable_const C).mono' (hm.mul hψ.continuous.measurable).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with x hx
    rw [norm_mul,Real.norm_of_nonneg measureReal_nonneg]
    exact (mul_le_mul measureReal_le_one (hC _ ⟨x,Ioc_subset_Icc_self hx,rfl⟩)
      (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hTest (m : ℝ → ProbabilityMeasure ℝ) (hmC : Continuous m)
      (hm : ∀ t ∈ Icc 0 T, ∀ᵐ x ∂(m t : Measure ℝ), x ∈ Icc l r)
      (hE : HasScalarWeakEquationWithDrift m a b T) :
      (∫ x,φ x ∂(m t : Measure ℝ))-(∫ x,φ x ∂(m 0 : Measure ℝ)) =
        -(∫ u in 0..t,∫ x in Ioo l r,G u x ∂(m u : Measure ℝ)) := by
    rw [hE φ hφ hφc t ht,add_sub_cancel_left,← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr_ae_restrict
    rw [uIoc_of_le ht.1]
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with u hu
    rw [← integral_neg,← integral_indicator measurableSet_Ioo]
    apply integral_congr_ae
    filter_upwards [hm u ⟨hu.1.le,hu.2.trans ht.2⟩] with x hx
    by_cases hxi : x ∈ Ioo l r
    · rw [indicator_of_mem hxi,(hφE x hx).2.1,(hφE x hx).2.2]
      dsimp [G]
      ring
    · rw [indicator_of_notMem hxi]
      have he : x=l ∨ x=r := by
        by_contra hn
        push_neg at hn
        exact hxi ⟨lt_of_le_of_ne hx.1 hn.1.symm,lt_of_le_of_ne hx.2 hn.2⟩
      rcases he with rfl | rfl
      · simp [(hae u).1,(hae u).2.2.1]
      · simp [(hae u).2.1,(hae u).2.2.2]
  have hInt (m : ℝ → ProbabilityMeasure ℝ) (hmC : Continuous m) :
      IntervalIntegrable (fun u => ∫ x in Ioo l r,G u x ∂(m u : Measure ℝ)) volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1]
    have hm : Measurable (fun u => ∫ x in Ioo l r,G u x ∂(m u : Measure ℝ)) := by
      simp_rw [← integral_indicator measurableSet_Ioo]
      have hG : Measurable (fun z : ℝ × ℝ => (Ioo l r).indicator (G z.1) z.2) := by
        apply Measurable.ite (measurable_snd measurableSet_Ioo) _ measurable_const
        exact ((ha.div_const 2).mul (hdψ.measurable.comp measurable_snd)).add
          (hb.mul (hψ.continuous.measurable.comp measurable_snd))
      have hG' : StronglyMeasurable (Function.uncurry (fun u x => (Ioo l r).indicator (G u) x)) :=
        hG.stronglyMeasurable
      exact (hG'.integral_kernel_prod_right (κ := narrowContinuousKernel m hmC)).measurable
    apply (integrable_const (A*D/2+B*C)).mono' hm.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with u hu
    rw [← integral_indicator measurableSet_Ioo]
    suffices h : ∀ᵐ x ∂(m u : Measure ℝ), ‖(Ioo l r).indicator (G u) x‖ ≤ A*D/2+B*C by
      simpa only [probReal_univ,mul_one] using norm_integral_le_of_norm_le_const h
    refine ae_of_all _ (fun x => ?_)
    by_cases hx : x ∈ Ioo l r
    · rw [indicator_of_mem hx]
      have huT : u ∈ Icc 0 T := ⟨hu.1.le,hu.2.trans ht.2⟩
      obtain ⟨ha',hb'⟩ := hbd u huT x (Ioo_subset_Icc_self hx)
      have hd' := hD _ ⟨x,Ioo_subset_Icc_self hx,rfl⟩
      have hψ' := hC _ ⟨x,Ioo_subset_Icc_self hx,rfl⟩
      refine (norm_add_le ..).trans ?_
      simp only [G,norm_mul,norm_div,Real.norm_eq_abs,abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hA' := mul_le_mul ha' hd' (norm_nonneg _) ((abs_nonneg _).trans ha')
      have hB' := mul_le_mul hb' hψ' (norm_nonneg _) ((abs_nonneg _).trans hb')
      simp only [Real.norm_eq_abs] at hA' hB'
      linarith only [hA',hB']
    · rw [indicator_of_notMem hx,norm_zero]
      have hD₀ := (norm_nonneg _).trans (hD _ ⟨l,⟨le_rfl,hlr⟩,rfl⟩)
      have hC₀ := (norm_nonneg _).trans (hC _ ⟨l,⟨le_rfl,hlr⟩,rfl⟩)
      have hh := hbd 0 h₀ l ⟨le_rfl,hlr⟩
      exact add_nonneg (div_nonneg (mul_nonneg ((abs_nonneg _).trans hh.1) hD₀) (by norm_num))
        (mul_nonneg ((abs_nonneg _).trans hh.2) hC₀)
  have hPairDiff (u : ℝ) (hu : u ∈ Icc 0 T) :
      (∫ x in Ioc l r,F u x*ψ x) =
        (∫ x,φ x ∂(q u : Measure ℝ))-(∫ x,φ x ∂(p u : Measure ℝ)) := by
    simp only [F,sub_mul]
    rw [integral_sub (hCum (q u)) (hCum (p u)),hPair (q u) (hq u hu),hPair (p u) (hp u hu)]
  rw [hPairDiff t ht,hPairDiff 0 h₀,intervalIntegral.integral_sub (hInt p hpC) (hInt q hqC)]
  linarith only [hTest q hqC hq hEq,hTest p hpC hp hEp]

end LSV
