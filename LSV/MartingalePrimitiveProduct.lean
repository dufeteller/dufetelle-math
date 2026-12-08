import LSV.LocalizedPredictableAverages
import LSV.PlanarStoppedPastTests
import DufetelleMath.StochasticCalculus.MartingalePrimitiveProduct

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
set_option autoImplicit false
-- Compatibility statements retain their historical binders.
set_option linter.unusedVariables false
namespace LSV
noncomputable section

/-- An integrable (not necessarily bounded) past multiplier annihilates
a martingale increment whenever its products with the martingale are integrable. -/
theorem martingale_integrable_past_increment_integral_zero
    {Ω ι:Type*} [MeasurableSpace Ω] [Preorder ι]
    (μ:Measure Ω) [IsProbabilityMeasure μ]
    (ℱ:Filtration ι (inferInstance:MeasurableSpace Ω))
    (M:ι→Ω→ℝ) (hM:Martingale M ℱ μ) (s t:ι) (hst:s≤t)
    (H:Ω→ℝ) (hH:StronglyMeasurable[ℱ s] H)
    (hi:∀v:ι,Integrable (fun u=>H u*M v u) μ) :
    (∫u,H u*(M t u-M s u) ∂μ)=0 := by
  apply DufetelleMath.Probability.martingale_integrable_past_increment_integral_zero
    hM hst hH.aestronglyMeasurable
  simpa only [mul_sub] using (hi t).sub' (hi s)

theorem martingale_integrable_past_setIncrement_zero
    {Ω ι:Type*} [MeasurableSpace Ω] [Preorder ι]
    (μ:Measure Ω) [IsProbabilityMeasure μ]
    (ℱ:Filtration ι (inferInstance:MeasurableSpace Ω))
    (M:ι→Ω→ℝ) (hM:Martingale M ℱ μ)
    (K:ℝ) (hb:∀ᵐu∂μ,∀v,‖M v u‖≤K)
    (s t:ι) (hst:s≤t) (E:Set Ω) (hE:MeasurableSet[ℱ s] E)
    (H:Ω→ℝ) (hH:StronglyMeasurable[ℱ s] H) (hiH:Integrable H μ) :
    (∫u in E,H u*(M t u-M s u) ∂μ)=0 := by
  exact DufetelleMath.Probability.martingale_integrable_past_setIncrement_zero hM hst hE hH hiH
    (hb.mono fun u hu => (norm_sub_le _ _).trans (add_le_add (hu t) (hu s)))

namespace OriginalLSVCoefficientValues

/-- The time primitive of a progressive field is adapted. No integrability
assumption is needed for this measurability statement. -/
theorem progressivePrimitive_adapted
    (d:OriginalLSVCoefficientValues) (hT:0≤d.T)
    {Ω:Type*} [MeasurableSpace Ω]
    (ℱ:Filtration (Icc (0:ℝ) d.T) (inferInstance:MeasurableSpace Ω))
    (U:Icc (0:ℝ) d.T→Ω→ℝ) (hU:IsStronglyProgressive ℱ U) :
    StronglyAdapted ℱ (fun t u=>∫s in Ioc 0 t.1,d.progressiveRealExtension hT U s u) := by
  exact DufetelleMath.Probability.progressivePrimitive_adapted hT ℱ U hU

/-- A bounded progressive process preserves the time-law L¹ budget of a
progressive field under pointwise multiplication. -/
theorem progressive_integrable_mul_bounded_process
    (d:OriginalLSVCoefficientValues) (hT:0≤d.T)
    {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) [IsProbabilityMeasure μ]
    (ℱ:Filtration (Icc (0:ℝ) d.T) (inferInstance:MeasurableSpace Ω))
    (M:Icc (0:ℝ) d.T→Ω→ℝ) (hMp:IsStronglyProgressive ℱ M) (K:ℝ) (hb:∀ᵐu∂μ,∀t,‖M t u‖≤K)
    (U:Icc (0:ℝ) d.T→Ω→ℝ) (hU:IsStronglyProgressive ℱ U)
    (hi:Integrable (fun w:ℝ×Ω=>d.progressiveRealExtension hT U w.1 w.2)
      ((volume.restrict (Ioc 0 d.T)).prod μ)) :
    Integrable (fun w:ℝ×Ω=>d.progressiveRealExtension hT U w.1 w.2*
      d.progressiveRealExtension hT M w.1 w.2) ((volume.restrict (Ioc 0 d.T)).prod μ) := by
  exact DufetelleMath.StochasticCalculus.progressive_integrable_mul_bounded_process
    hT μ ℱ M hMp K hb U hi

/-- Multiplication by a uniformly bounded continuous martingale preserves
time-law L1 integrability of a progressive field. The bound is almost sure
and simultaneous in time, as supplied by localization. -/
theorem progressive_integrable_mul_bounded_martingale
    (d:OriginalLSVCoefficientValues) (hT:0≤d.T)
    {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) [IsProbabilityMeasure μ]
    (ℱ:Filtration (Icc (0:ℝ) d.T) (inferInstance:MeasurableSpace Ω))
    (M:Icc (0:ℝ) d.T→Ω→ℝ) (hM:Martingale M ℱ μ)
    (hc:∀u,Continuous (M · u)) (K:ℝ) (hb:∀ᵐu∂μ,∀t,‖M t u‖≤K)
    (U:Icc (0:ℝ) d.T→Ω→ℝ) (hU:IsStronglyProgressive ℱ U)
    (hi:Integrable (fun w:ℝ×Ω=>d.progressiveRealExtension hT U w.1 w.2)
      ((volume.restrict (Ioc 0 d.T)).prod μ)) :
    Integrable (fun w:ℝ×Ω=>d.progressiveRealExtension hT U w.1 w.2*
      d.progressiveRealExtension hT M w.1 w.2) ((volume.restrict (Ioc 0 d.T)).prod μ) := by
  exact DufetelleMath.StochasticCalculus.progressive_integrable_mul_bounded_martingale
    hT μ ℱ M hM hc K hb U hi


/-- The integration-by-parts correction for a time primitive and a
martingale. This definition uses only ordinary Lebesgue integrals. -/
def martingalePrimitiveProduct (d:OriginalLSVCoefficientValues) (hT:0≤d.T)
    {Ω:Type*} (M U:Icc (0:ℝ) d.T→Ω→ℝ) (t:Icc (0:ℝ) d.T) (u:Ω) : ℝ :=
  (∫s in Ioc 0 t.1,d.progressiveRealExtension hT U s u)*M t u-
    ∫s in Ioc 0 t.1,d.progressiveRealExtension hT U s u*d.progressiveRealExtension hT M s u

/-- The Fubini identity for the primitive correction only needs progressivity
and a simultaneous bound on the process. -/
theorem martingalePrimitiveProduct_integrable_setIntegral_of_progressive
    (d:OriginalLSVCoefficientValues) (hT:0≤d.T)
    {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) [IsProbabilityMeasure μ]
    (ℱ:Filtration (Icc (0:ℝ) d.T) (inferInstance:MeasurableSpace Ω))
    (M:Icc (0:ℝ) d.T→Ω→ℝ) (hMp:IsStronglyProgressive ℱ M) (K:ℝ) (hb:∀ᵐu∂μ,∀t,‖M t u‖≤K)
    (U:Icc (0:ℝ) d.T→Ω→ℝ) (hU:IsStronglyProgressive ℱ U)
    (hi:Integrable (fun w:ℝ×Ω=>d.progressiveRealExtension hT U w.1 w.2)
      ((volume.restrict (Ioc 0 d.T)).prod μ))
    (t:Icc (0:ℝ) d.T) (E:Set Ω) (hE:MeasurableSet E) :
    Integrable (d.martingalePrimitiveProduct hT M U t) μ ∧
    (∫u in E,d.martingalePrimitiveProduct hT M U t u ∂μ)=
      ∫r in Ioc 0 t.1,∫u in E,d.progressiveRealExtension hT U r u*
        (M t u-d.progressiveRealExtension hT M r u) ∂μ := by
  exact DufetelleMath.StochasticCalculus.martingalePrimitiveProduct_integrable_setIntegral_of_progressive
    hT μ ℱ M hMp K hb U hi t E

/-- Fubini for the actual product correction, including integration on
an arbitrary measurable event. Integrability follows from L1 drift and
the localized bound on the martingale. -/
theorem martingalePrimitiveProduct_integrable_setIntegral
    (d:OriginalLSVCoefficientValues) (hT:0≤d.T)
    {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) [IsProbabilityMeasure μ]
    (ℱ:Filtration (Icc (0:ℝ) d.T) (inferInstance:MeasurableSpace Ω))
    (M:Icc (0:ℝ) d.T→Ω→ℝ) (hM:Martingale M ℱ μ)
    (hc:∀u,Continuous (M · u)) (K:ℝ) (hb:∀ᵐu∂μ,∀t,‖M t u‖≤K)
    (U:Icc (0:ℝ) d.T→Ω→ℝ) (hU:IsStronglyProgressive ℱ U)
    (hi:Integrable (fun w:ℝ×Ω=>d.progressiveRealExtension hT U w.1 w.2)
      ((volume.restrict (Ioc 0 d.T)).prod μ))
    (t:Icc (0:ℝ) d.T) (E:Set Ω) (hE:MeasurableSet E) :
    Integrable (d.martingalePrimitiveProduct hT M U t) μ ∧
    (∫u in E,d.martingalePrimitiveProduct hT M U t u ∂μ)=
      ∫r in Ioc 0 t.1,∫u in E,d.progressiveRealExtension hT U r u*
        (M t u-d.progressiveRealExtension hT M r u) ∂μ := by
  exact DufetelleMath.StochasticCalculus.martingalePrimitiveProduct_integrable_setIntegral
    hT μ ℱ M hM hc K hb U hi t E


/-- The primitive correction is a true martingale for any bounded strongly
progressive martingale, allowing discontinuous paths. -/
theorem martingalePrimitiveProduct_martingale_of_progressive
    (d:OriginalLSVCoefficientValues) (hT:0≤d.T)
    {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) [IsProbabilityMeasure μ]
    (ℱ:Filtration (Icc (0:ℝ) d.T) (inferInstance:MeasurableSpace Ω))
    (M:Icc (0:ℝ) d.T→Ω→ℝ) (hM:Martingale M ℱ μ)
    (hMp:IsStronglyProgressive ℱ M) (K:ℝ) (hb:∀ᵐu∂μ,∀t,‖M t u‖≤K)
    (U:Icc (0:ℝ) d.T→Ω→ℝ) (hU:IsStronglyProgressive ℱ U)
    (hi:Integrable (fun w:ℝ×Ω=>d.progressiveRealExtension hT U w.1 w.2)
      ((volume.restrict (Ioc 0 d.T)).prod μ)) :
    Martingale (d.martingalePrimitiveProduct hT M U) ℱ μ := by
  exact DufetelleMath.StochasticCalculus.martingalePrimitiveProduct_martingale_of_progressive
    hT μ ℱ M hM hMp K hb U hU hi

/-- Integration by parts against an L1 progressive drift preserves the
martingale property when the driver is localized bounded. The proof uses
conditional expectation and Fubini, without assuming an Itô integral or a
quadratic compensator for the driver. -/
theorem martingalePrimitiveProduct_martingale
    (d:OriginalLSVCoefficientValues) (hT:0≤d.T)
    {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) [IsProbabilityMeasure μ]
    (ℱ:Filtration (Icc (0:ℝ) d.T) (inferInstance:MeasurableSpace Ω))
    (M:Icc (0:ℝ) d.T→Ω→ℝ) (hM:Martingale M ℱ μ)
    (hc:∀u,Continuous (M · u)) (K:ℝ) (hb:∀ᵐu∂μ,∀t,‖M t u‖≤K)
    (U:Icc (0:ℝ) d.T→Ω→ℝ) (hU:IsStronglyProgressive ℱ U)
    (hi:Integrable (fun w:ℝ×Ω=>d.progressiveRealExtension hT U w.1 w.2)
      ((volume.restrict (Ioc 0 d.T)).prod μ)) :
    Martingale (d.martingalePrimitiveProduct hT M U) ℱ μ := by
  exact DufetelleMath.StochasticCalculus.martingalePrimitiveProduct_martingale
    hT μ ℱ M hM hc K hb U hU hi


end OriginalLSVCoefficientValues
end
end LSV
