import LSV.ScalarDistributionMollifier
import LSV.ScalarResolventTestEquation
import DufetelleMath.MeasureTheory.WeightedConvolution

open MeasureTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Spatial smoothing of a weighted law. The original law may be singular. -/
def scalarMeasureConvolution (μ : ProbabilityMeasure ℝ) (K f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y, K (x-y)*f y ∂(μ : Measure ℝ)

private theorem integrable_weight_of_bound (μ : ProbabilityMeasure ℝ) (f : ℝ → ℝ)
    (hf : Measurable f) (A : ℝ) (hb : ∀ y, |f y| ≤ A) : Integrable f (μ : Measure ℝ) :=
  (integrable_const A).mono' hf.aestronglyMeasurable
    (ae_of_all _ (by simpa only [Real.norm_eq_abs] using hb))

private theorem scalarMeasureConvolution_eq_weighted (μ : ProbabilityMeasure ℝ)
    (K f : ℝ → ℝ) :
    scalarMeasureConvolution μ K f = DufetelleMath.MeasureTheory.weightedConvolution μ K f :=
  funext fun x => (DufetelleMath.MeasureTheory.weightedConvolution_apply μ K f x).symm

theorem scalarMeasureConvolution_slice_integrable
    (μ : ProbabilityMeasure ℝ) (K f : ℝ → ℝ)
    (hK : Continuous K) (hc : HasCompactSupport K)
    (hf : Measurable f) (A : ℝ) (hb : ∀ y, |f y|≤A) (x : ℝ) :
    Integrable (fun y => K (x-y)*f y) (μ : Measure ℝ) := by
  exact DufetelleMath.MeasureTheory.weightedConvolution_slice_integrable hK hc
    (integrable_weight_of_bound μ f hf A hb) x

-- Keep the historical continuous scalar action in this public signature.
attribute [local instance 2000] IsModuleTopology.toContinuousSMul in
/-- Differentiation under the law integral uses only a bound on the weight;
no density and no moment of the law is required. -/
theorem scalarMeasureConvolution_hasDerivAt
    (μ : ProbabilityMeasure ℝ) (K f : ℝ → ℝ)
    (hK : ContDiff ℝ ∞ K) (hc : HasCompactSupport K)
    (hf : Measurable f) (A : ℝ) (hb : ∀ y, |f y|≤A) (x : ℝ) :
    HasDerivAt (scalarMeasureConvolution μ K f)
      (scalarMeasureConvolution μ (deriv K) f x) x := by
  simp only [scalarMeasureConvolution_eq_weighted]
  exact DufetelleMath.MeasureTheory.weightedConvolution_hasDerivAt hK hc
    (integrable_weight_of_bound μ f hf A hb) x

theorem scalarMeasureConvolution_smooth
    (μ : ProbabilityMeasure ℝ) (K f : ℝ → ℝ)
    (hK : ContDiff ℝ ∞ K) (hc : HasCompactSupport K)
    (hf : Measurable f) (A : ℝ) (hb : ∀ y, |f y|≤A) :
    ContDiff ℝ ∞ (scalarMeasureConvolution μ K f) := by
  rw [scalarMeasureConvolution_eq_weighted]
  exact DufetelleMath.MeasureTheory.weightedConvolution_contDiff hK hc
    (integrable_weight_of_bound μ f hf A hb)

/-- Fubini gives the exact spatial mass of the weighted smoothing. -/
theorem scalarMeasureConvolution_integrable_mass
    (μ : ProbabilityMeasure ℝ) (K f : ℝ → ℝ)
    (hK : Continuous K) (hc : HasCompactSupport K)
    (hf : Measurable f) (A : ℝ) (hb : ∀ y, |f y|≤A) :
    Integrable (scalarMeasureConvolution μ K f) ∧
    (∫ x, scalarMeasureConvolution μ K f x)=(∫ x,K x)*(∫ y,f y ∂(μ : Measure ℝ)) := by
  rw [scalarMeasureConvolution_eq_weighted]
  exact DufetelleMath.MeasureTheory.weightedConvolution_integrable_mass
    (hK.integrable_of_hasCompactSupport hc) (integrable_weight_of_bound μ f hf A hb)

/-- Concrete positive smoothing of a probability, using the existing compact
approximate identity. -/
def scalarMollifiedLaw (n : ℕ) (μ : ProbabilityMeasure ℝ) : ℝ → ℝ :=
  scalarMeasureConvolution μ (entropyScalarKernel n) (fun _ => 1)

def scalarMollifiedLawFlux (n : ℕ) (μ : ProbabilityMeasure ℝ) (a : ℝ → ℝ) : ℝ → ℝ :=
  scalarMeasureConvolution μ (entropyScalarKernel n) a

theorem scalarMollifiedLaw_smooth (n : ℕ) (μ : ProbabilityMeasure ℝ) :
    ContDiff ℝ ∞ (scalarMollifiedLaw n μ) :=
  scalarMeasureConvolution_smooth μ _ _ (entropyScalarKernel_smooth n) (entropyScalarKernel_compact n)
    measurable_const 1 (fun _ => by norm_num)

theorem scalarMollifiedLaw_nonnegative (n : ℕ) (μ : ProbabilityMeasure ℝ) (x : ℝ) :
    0≤scalarMollifiedLaw n μ x := by
  rw [scalarMollifiedLaw, scalarMeasureConvolution_eq_weighted]
  exact DufetelleMath.MeasureTheory.weightedConvolution_nonneg
    (entropyScalarKernel_nonnegative n) (ae_of_all _ fun _ => zero_le_one) x

theorem scalarMollifiedLaw_integrable_mass (n : ℕ) (μ : ProbabilityMeasure ℝ) :
    Integrable (scalarMollifiedLaw n μ) ∧ (∫ x,scalarMollifiedLaw n μ x)=1 := by
  have hh := scalarMeasureConvolution_integrable_mass μ _ (fun _ => 1)
    (entropyScalarKernel_smooth n).continuous (entropyScalarKernel_compact n)
    measurable_const 1 (fun _ => by norm_num)
  have hm : (∫ x,entropyScalarKernel n x)=1 := (entropyScalarBump n).integral_normed
  simpa [scalarMollifiedLaw,hm] using hh

/-- Ellipticity survives smoothing as an ORDER relation for the flux, without
commutators, density assumptions, or differentiating the original coefficient. -/
theorem scalarMollifiedLawFlux_sandwich
    (n : ℕ) (μ : ProbabilityMeasure ℝ) (a : ℝ → ℝ) (ha : Measurable a)
    (amin amax : ℝ) (hmin : 0≤amin) (hb : ∀ y,amin≤a y ∧ a y≤amax) (x : ℝ) :
    amin*scalarMollifiedLaw n μ x≤scalarMollifiedLawFlux n μ a x ∧
    scalarMollifiedLawFlux n μ a x≤amax*scalarMollifiedLaw n μ x := by
  have hK := (entropyScalarKernel_smooth n).continuous
  obtain ⟨C, hC⟩ := hK.bounded_above_of_compact_support (entropyScalarKernel_compact n)
  have hK0 := entropyScalarKernel_nonnegative n
  have hab (y : ℝ) : |a y| ≤ amax := by
    rw [abs_of_nonneg (hmin.trans (hb y).1)]
    exact (hb y).2
  have hi := integrable_weight_of_bound μ a ha amax hab
  simp only [scalarMollifiedLaw, scalarMollifiedLawFlux, scalarMeasureConvolution_eq_weighted]
  constructor
  · rw [← DufetelleMath.MeasureTheory.weightedConvolution_const_mul_weight]
    simp only [mul_one]
    exact DufetelleMath.MeasureTheory.weightedConvolution_mono_weight hK.measurable hC hK0
      (integrable_const amin) hi (ae_of_all _ fun y => (hb y).1) x
  · rw [← DufetelleMath.MeasureTheory.weightedConvolution_const_mul_weight]
    simp only [mul_one]
    exact DufetelleMath.MeasureTheory.weightedConvolution_mono_weight hK.measurable hC hK0
      hi (integrable_const amax) (ae_of_all _ fun y => (hb y).2) x

theorem scalarMeasureConvolution_joint_measurable
    (q : ℝ → ProbabilityMeasure ℝ) (hq : Continuous q)
    (K : ℝ → ℝ) (hK : Measurable K) (a : ℝ × ℝ → ℝ) (ha : Measurable a) :
    Measurable (fun z : ℝ × ℝ => scalarMeasureConvolution (q z.1) K (fun y => a (z.1,y)) z.2) := by
  simp only [scalarMeasureConvolution_eq_weighted]
  exact DufetelleMath.MeasureTheory.weightedConvolution_joint_measurable
    (narrowContinuousKernel (fun z : ℝ × ℝ => q z.1) (hq.comp continuous_fst)) hK ha

theorem scalarMollifiedLaw_joint_measurable
    (q : ℝ → ProbabilityMeasure ℝ) (hq : Continuous q) (n : ℕ) :
    Measurable (fun z : ℝ × ℝ => scalarMollifiedLaw n (q z.1) z.2) :=
  scalarMeasureConvolution_joint_measurable q hq _ (entropyScalarKernel_smooth n).continuous.measurable
    (fun _ => 1) measurable_const

theorem scalarMollifiedLaw_uniform_bound (n : ℕ) :
    ∃ C : ℝ,0≤C ∧ ∀ (μ : ProbabilityMeasure ℝ) (x : ℝ), scalarMollifiedLaw n μ x≤C := by
  obtain ⟨C, hC⟩ := (entropyScalarKernel_smooth n).continuous.bounded_above_of_compact_support
    (entropyScalarKernel_compact n)
  refine ⟨C, (norm_nonneg _).trans (hC 0), ?_⟩
  intro μ x
  have h := DufetelleMath.MeasureTheory.norm_weightedConvolution_le
    (μ := (μ : Measure ℝ)) (f := fun _ => 1) hC (integrable_const 1) x
  have hb : ‖scalarMollifiedLaw n μ x‖ ≤ C := by
    simpa [scalarMollifiedLaw, scalarMeasureConvolution_eq_weighted] using h
  exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hb)

theorem scalarMollifiedLawFlux_deriv
    (n : ℕ) (μ : ProbabilityMeasure ℝ) (a : ℝ → ℝ) (ha : Measurable a)
    (A : ℝ) (hb : ∀ y,|a y|≤A) (x : ℝ) :
    deriv (scalarMollifiedLawFlux n μ a) x=
      scalarMeasureConvolution μ (deriv (entropyScalarKernel n)) a x :=
  (scalarMeasureConvolution_hasDerivAt μ _ a (entropyScalarKernel_smooth n)
    (entropyScalarKernel_compact n) ha A hb x).deriv

theorem scalarMollifiedLawFlux_second_deriv
    (n : ℕ) (μ : ProbabilityMeasure ℝ) (a : ℝ → ℝ) (ha : Measurable a)
    (A : ℝ) (hb : ∀ y,|a y|≤A) (x : ℝ) :
    deriv (deriv (scalarMollifiedLawFlux n μ a)) x=
      scalarMeasureConvolution μ (deriv (deriv (entropyScalarKernel n))) a x := by
  rw [show deriv (scalarMollifiedLawFlux n μ a)=scalarMeasureConvolution μ (deriv (entropyScalarKernel n)) a
    from funext (scalarMollifiedLawFlux_deriv n μ a ha A hb)]
  exact (scalarMeasureConvolution_hasDerivAt μ _ a (entropyScalarKernel_smooth n).deriv'
    (entropyScalarKernel_compact n).deriv ha A hb x).deriv

theorem entropyReflectedTest_second_derivative (n : ℕ) (x y : ℝ) :
    deriv (deriv (entropyReflectedTest n x : ℝ → ℝ)) y=
      deriv (deriv (entropyScalarKernel n)) (x-y) := by
  rw [show deriv (entropyReflectedTest n x : ℝ → ℝ)=(fun y => -deriv (entropyScalarKernel n) (x-y))
    from funext (entropyReflectedTest_derivative n x)]
  have hd : ContDiff ℝ ∞ (deriv (entropyScalarKernel n)) := (entropyScalarKernel_smooth n).deriv'
  simpa only [Function.comp_def,mul_neg,mul_one,sub_zero,zero_sub,neg_neg,id_eq] using!
    (((hd.differentiable (by simp) (x-y)).hasDerivAt.comp y
      ((hasDerivAt_const y x).sub (hasDerivAt_id y))).neg).deriv

/-- The smoothed equation is derived by actual compact tests. Both spatial
flux derivatives are the derivatives of the same explicit convolution. -/
theorem scalarMollifiedLaw_evolution
    (q : ℝ → ProbabilityMeasure ℝ) (a : ℝ × ℝ → ℝ) (ha : Measurable a)
    (T A : ℝ) (hb : ∀ t∈Icc 0 T,∀ x,|a (t,x)|≤A)
    (heq : ∀ f : ℝ → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      ∀ t∈Icc 0 T,(∫ x,f x ∂(q t : Measure ℝ))=(∫ x,f x ∂(q 0 : Measure ℝ))+
        ∫ s in 0..t,∫ x,a (s,x)/2*(deriv (deriv f) x-deriv f x) ∂(q s : Measure ℝ))
    (n : ℕ) (x : ℝ) (t : ℝ) (ht : t∈Icc 0 T) :
    scalarMollifiedLaw n (q t) x=scalarMollifiedLaw n (q 0) x+
      ∫ s in 0..t,(deriv (deriv (scalarMollifiedLawFlux n (q s) (fun y => a (s,y)))) x+
        deriv (scalarMollifiedLawFlux n (q s) (fun y => a (s,y))) x)/2 := by
  have hh := heq (entropyReflectedTest n x) (entropyReflectedTest n x).property.1
    (entropyReflectedTest n x).property.2 t ht
  change (∫ y,entropyScalarKernel n (x-y) ∂(q t : Measure ℝ)) = _ at hh
  change (∫ y,entropyScalarKernel n (x-y)*1 ∂(q t : Measure ℝ))=_
  simp only [mul_one]
  rw [hh]
  apply congrArg₂ (· + ·)
  · simp only [scalarMollifiedLaw,scalarMeasureConvolution,entropyReflectedTest,mul_one]
  apply intervalIntegral.integral_congr_ae
  rw [uIoc_of_le ht.1]
  exact ae_of_all _ (fun s hs => by
    have hsT : s∈Icc 0 T := ⟨hs.1.le,hs.2.trans ht.2⟩
    have ham : Measurable (fun y => a (s,y)) := ha.comp (measurable_const.prodMk measurable_id)
    rw [scalarMollifiedLawFlux_second_deriv n (q s) _ ham A (hb s hsT),
      scalarMollifiedLawFlux_deriv n (q s) _ ham A (hb s hsT)]
    have hd : ContDiff ℝ ∞ (deriv (entropyScalarKernel n)) := (entropyScalarKernel_smooth n).deriv'
    have hdd : ContDiff ℝ ∞ (deriv (deriv (entropyScalarKernel n))) := hd.deriv'
    have h1 := scalarMeasureConvolution_slice_integrable (q s) (deriv (entropyScalarKernel n))
      (fun y => a (s,y)) hd.continuous
      (entropyScalarKernel_compact n).deriv ham A (hb s hsT) x
    have h2 := scalarMeasureConvolution_slice_integrable (q s) (deriv (deriv (entropyScalarKernel n)))
      (fun y => a (s,y)) hdd.continuous
      (entropyScalarKernel_compact n).deriv.deriv ham A (hb s hsT) x
    unfold scalarMeasureConvolution
    rw [← integral_add h2 h1,← integral_div]
    apply integral_congr_ae
    exact ae_of_all _ (fun y => by
      dsimp only
      simp only [entropyReflectedTest_second_derivative,entropyReflectedTest_derivative]
      ring))

end
end LSV
