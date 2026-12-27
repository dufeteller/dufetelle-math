/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.ConditionalGaussianJointLaw
import Foundations.Analysis.IntegratedTaylorRemainder

/-! Taylor bounds for bounded Borel payoffs under conditionally
Gaussian return laws. -/

open Real Set MeasureTheory Filter ProbabilityTheory
open scoped BigOperators

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

/-- Mean jets and affine variances of conditional return coordinates
along a unit parameter segment. -/
structure ConditionalGaussianSegment (Ω ι : Type*) where
  mean : ℝ → Ω → ι → ℝ
  meanSlope : ℝ → Ω → ι → ℝ
  meanCurvature : ℝ → Ω → ι → ℝ
  varianceMultiplier : Ω → ι → ℝ
  baseVariance : Ω → ι → ℝ
  varianceSlope : Ω → ι → ℝ
  multiplier_pos : ∀ ω i, 0 < varianceMultiplier ω i
  variance_pos : ∀ t ∈ Icc (0:ℝ) 1, ∀ ω i, 0 < baseVariance ω i+varianceSlope ω i*t
  hasDerivAt_mean : ∀ t ∈ Icc (0:ℝ) 1, ∀ ω i,
    HasDerivAt (fun u => mean u ω i) (meanSlope t ω i) t
  hasDerivAt_meanSlope : ∀ t ∈ Icc (0:ℝ) 1, ∀ ω i,
    HasDerivAt (fun u => meanSlope u ω i) (meanCurvature t ω i) t

namespace ConditionalGaussianSegment

variable {Ω ι : Type*} [Fintype ι] (G : ConditionalGaussianSegment Ω ι)

/-- The positive square root of the conditional affine variance. -/
noncomputable def scale (t : ℝ) (ω : Ω) (i : ι) : ℝ :=
  Real.sqrt (G.varianceMultiplier ω i*(G.baseVariance ω i+G.varianceSlope ω i*t))

/-- The mean slope divided by the conditional scale. -/
noncomputable def normalizedMeanSlope (t : ℝ) (ω : Ω) (i : ι) : ℝ :=
  G.meanSlope t ω i / G.scale t ω i

/-- The relative slope of the conditional scale. -/
noncomputable def relativeScaleSlope (t : ℝ) (ω : Ω) (i : ι) : ℝ :=
  G.varianceSlope ω i/(2*(G.baseVariance ω i+G.varianceSlope ω i*t))

/-- The mean curvature divided by the conditional scale. -/
noncomputable def normalizedMeanCurvature (t : ℝ) (ω : Ω) (i : ι) : ℝ :=
  G.meanCurvature t ω i / G.scale t ω i

/-- The product density in fixed return coordinates. -/
noncomputable def density (t : ℝ) (z : Ω × (ι → ℝ)) : ℝ :=
  ∏ i, conditionalGaussianDensity (z.2 i) (G.mean t z.1 i) (G.scale t z.1 i)

/-- The sum of the conditional scores in fixed return coordinates. -/
noncomputable def score (t : ℝ) (z : Ω × (ι → ℝ)) : ℝ :=
  ∑ i, conditionalGaussianScore (z.2 i) (G.mean t z.1 i) (G.scale t z.1 i)
    (G.normalizedMeanSlope t z.1 i) (G.relativeScaleSlope t z.1 i)

/-- The derivative of the summed score at fixed returns. -/
noncomputable def scoreSlope (t : ℝ) (z : Ω × (ι → ℝ)) : ℝ :=
  ∑ i, conditionalGaussianScoreSlope (G.normalizedMeanSlope t z.1 i) (G.relativeScaleSlope t z.1 i)
    (G.normalizedMeanCurvature t z.1 i) ((z.2 i-G.mean t z.1 i)/G.scale t z.1 i)

/-- The coordinate budget in (S) before integrating the factor law. -/
noncomputable def secondVariationBudget (t : ℝ) (ω : Ω) : ℝ :=
  ∑ i, (2*(G.normalizedMeanSlope t ω i)^2+8*(G.relativeScaleSlope t ω i)^2+
    4*|G.normalizedMeanSlope t ω i*G.relativeScaleSlope t ω i|+|G.normalizedMeanCurvature t ω i|)

/-- The two derivatives of the product density along a parameter
segment, evaluated at fixed returns. -/
theorem density_variations {t : ℝ} (ht : t ∈ Icc 0 1) (z : Ω × (ι → ℝ)) :
    HasDerivAt (fun u => G.density u z) (G.density t z*G.score t z) t ∧
    HasDerivAt (fun u => G.density u z*G.score u z)
      (G.density t z*((G.score t z)^2+G.scoreSlope t z)) t :=
  conditionalGaussianJointDensity_variations (G.hasDerivAt_mean t ht z.1)
    (G.hasDerivAt_meanSlope t ht z.1) (G.multiplier_pos z.1) (G.variance_pos t ht z.1)

omit [Fintype ι] in
private theorem scale_pos {t : ℝ} (ht : t ∈ Icc 0 1) (ω : Ω) (i : ι) :
    0 < G.scale t ω i := Real.sqrt_pos.mpr
      (mul_pos (G.multiplier_pos ω i) (G.variance_pos t ht ω i))

variable [MeasurableSpace Ω]

/-- Bounded Borel payoffs under conditional Gaussian product laws
satisfy the integrated Taylor bound along the segment. The assumptions
state joint measurability, the pathwise absolute continuity supplied by
the stochastic integral representation and its second-moment budget. -/
theorem abs_integral_payoff_taylor_remainder_le
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {Φ : Ω × (ι → ℝ) → ℝ} (hΦ : Measurable Φ) {B M : ℝ} (hB₀ : 0 ≤ B) (hB : ∀ z, |Φ z| ≤ B)
    (h0M : Measurable (Function.uncurry (fun ω r => G.density 0 (ω,r))))
    (h1M : Measurable (Function.uncurry (fun ω r => G.density 1 (ω,r))))
    (hDM : Integrable (fun z => Φ z*G.density 0 z*G.score 0 z) (μ.prod volume))
    (hEM : Measurable (fun w : ℝ × (Ω × (ι → ℝ)) =>
      Φ w.2*G.density w.1 w.2*((G.score w.1 w.2)^2+G.scoreSlope w.1 w.2)))
    (hPath : ∀ᵐ z ∂μ.prod volume,
      AbsolutelyContinuousOnInterval (fun t => Φ z*G.density t z) 0 1 ∧
      AbsolutelyContinuousOnInterval (fun t => Φ z*G.density t z*G.score t z) 0 1)
    (hBound : ∀ᵐ t ∂volume.restrict (Ioc 0 1),
      Integrable (G.secondVariationBudget t) μ ∧
      (∫ ω, G.secondVariationBudget t ω ∂μ) ≤ M) :
    |(∫ z, Φ z*G.density 1 z ∂μ.prod volume) -
      (∫ z, Φ z*G.density 0 z ∂μ.prod volume) -
      (∫ z, Φ z*G.density 0 z*G.score 0 z ∂μ.prod volume)| ≤ B*M/2 := by
  let ν : Measure ℝ := volume.restrict (Ioc 0 1)
  let P : Measure (Ω × (ι → ℝ)) := μ.prod volume
  let F := fun t z => Φ z*G.density t z
  let D := fun t z => Φ z*G.density t z*G.score t z
  let E := fun t z => Φ z*G.density t z*((G.score t z)^2+G.scoreSlope t z)
  have hI (t : ℝ) (ht : t ∈ Icc 0 1) (hm : Measurable (F t)) : Integrable (F t) P := by
    apply (integrable_prod_iff hm.aestronglyMeasurable).2
    have hP (ω : Ω) := conditionalGaussian_jointDensity_integral_one (G.mean t ω) (G.scale t ω) (G.scale_pos ht ω)
    have hSlice : ∀ ω, Integrable (fun r => F t (ω,r)) volume ∧ (∫ r, ‖F t (ω,r)‖ ∂volume) ≤ B := by
      intro ω
      let p := fun r => G.density t (ω,r)
      have hpI : Integrable p volume := (hP ω).1
      have hp0 (r : ι → ℝ) : 0 ≤ p r := Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le
      have hD (r : ι → ℝ) : ‖F t (ω,r)‖ ≤ B*p r := by
        change ‖Φ (ω,r)*p r‖ ≤ B*p r
        rw [norm_mul,Real.norm_eq_abs,Real.norm_of_nonneg (hp0 r)]
        exact mul_le_mul_of_nonneg_right (hB _) (hp0 r)
      have hi := (hpI.const_mul B).mono' (hm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        (ae_of_all _ hD)
      refine ⟨hi,((integral_mono hi.norm (hpI.const_mul B) hD)).trans_eq ?_⟩
      rw [integral_const_mul,show (∫ r, p r ∂volume) = 1 from (hP ω).2,mul_one]
    refine ⟨ae_of_all _ fun ω => (hSlice ω).1,?_⟩
    apply (integrable_const B).mono' hm.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
    apply ae_of_all
    intro ω
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    exact (hSlice ω).2
  have hSliceE (t : ℝ) (ht : t ∈ Icc 0 1) (ω : Ω) :
      Integrable (fun r => E t (ω,r)) volume ∧
      (∫ r, ‖E t (ω,r)‖ ∂volume) ≤ B*G.secondVariationBudget t ω := by
    have hh := conditionalGaussian_secondVariation_payoff_bound (G.mean t ω) (G.scale t ω)
      (G.normalizedMeanSlope t ω) (G.relativeScaleSlope t ω) (G.normalizedMeanCurvature t ω)
      (G.scale_pos ht ω) (hΦ.comp (measurable_const.prodMk measurable_id)) hB₀ (fun r => hB (ω,r))
    simpa only [E,density,score,scoreSlope,conditionalGaussianScore,secondVariationBudget,Real.norm_eq_abs,
      Function.comp_apply,id_eq,zero_sub,div_one,sub_zero] using hh
  have hE₁ : ∀ᵐ t ∂ν, Integrable (E t) P ∧ (∫ z, |E t z| ∂P) ≤ B*M := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc,hBound] with t ht hB'
    let M₁ := fun ω => B*G.secondVariationBudget t ω
    have hM₁ : Integrable M₁ μ := hB'.1.const_mul B
    have hMi : Measurable (E t) := hEM.comp (measurable_const.prodMk measurable_id)
    have hEst ω := hSliceE t ⟨ht.1.le,ht.2⟩ ω
    have hMe : Integrable (E t) P := by
      apply (integrable_prod_iff hMi.aestronglyMeasurable).2
      refine ⟨ae_of_all _ fun ω => (hEst ω).1,?_⟩
      apply hM₁.mono' hMi.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
      apply ae_of_all
      intro ω
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      exact (hEst ω).2
    refine ⟨hMe,?_⟩
    have hFub := integral_prod (fun z => ‖E t z‖) hMe.norm
    simp only [Real.norm_eq_abs] at hFub
    rw [hFub]
    have hInt := integral_mono_ae hMe.integral_norm_prod_left hM₁ (ae_of_all _ fun ω => (hEst ω).2)
    change (∫ ω, ∫ r, ‖E t (ω,r)‖ ∂volume ∂μ) ≤ ∫ ω, B*G.secondVariationBudget t ω ∂μ at hInt
    rw [integral_const_mul] at hInt
    simpa only [Real.norm_eq_abs] using hInt.trans (mul_le_mul_of_nonneg_left hB'.2 hB₀)
  have hE : Integrable (Function.uncurry E) (ν.prod P) := by
    apply (integrable_prod_iff hEM.aestronglyMeasurable).2
    refine ⟨hE₁.mono fun _ h => h.1,?_⟩
    apply (integrable_const (B*M)).mono' hEM.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
    filter_upwards [hE₁] with t ht
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    simpa only [Real.norm_eq_abs] using ht.2
  have hPaths : ∀ᵐ z ∂P, AbsolutelyContinuousOnInterval (fun t => F t z) 0 1 ∧
      AbsolutelyContinuousOnInterval (fun t => D t z) 0 1 ∧
      (deriv (fun t => F t z) =ᵐ[ν] fun t => D t z) ∧
      (deriv (fun t => D t z) =ᵐ[ν] fun t => E t z) := by
    filter_upwards [hPath] with z hz
    refine ⟨hz.1,hz.2,?_⟩
    have hder : ∀ᵐ t ∂ν, deriv (fun t => F t z) t = D t z ∧ deriv (fun t => D t z) t = E t z := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have hv := G.density_variations ⟨ht.1.le,ht.2⟩ z
      have hd₁ := (hv.1.const_mul (Φ z)).deriv
      have hd₂ := (hv.2.const_mul (Φ z)).deriv
      change deriv (fun t => F t z) t = _ at hd₁
      have he₂ : (fun t => Φ z*(G.density t z*G.score t z)) = fun t => D t z := by
        funext t
        simp only [D,mul_assoc]
      rw [he₂] at hd₂
      exact ⟨by simpa only [D,mul_assoc] using hd₁,by simpa only [E,mul_assoc] using hd₂⟩
    exact ⟨hder.mono fun _ h => h.1,hder.mono fun _ h => h.2⟩
  exact Analysis.abs_integral_taylor_remainder_le P F D E
    (hI 0 ⟨le_rfl,zero_le_one⟩ (hΦ.mul h0M)) (hI 1 ⟨zero_le_one,le_rfl⟩ (hΦ.mul h1M))
    hDM hE hPaths (hE₁.mono fun _ ht => ht.2)

end ConditionalGaussianSegment
end DufetelleMath.MathematicalFinance
