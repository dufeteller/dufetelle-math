/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.FixedMomentPriceFirstRotation
import LSV.StrongExistence.FixedMomentCalibrationLaw
import LSV.StrongExistence.JointTwoDriverRealization
import LSV.StrongExistence.FixedMomentPlanarLawUniqueness

/-! Proposition 15.1 on the plane with the prescribed conditional moment. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal

noncomputable section

namespace LSV

/-- The spatial, drift and moment hypotheses of Proposition 15.1. -/
structure FixedMomentRegularity (T : ℝ)
    (a M b η : ℝ × ℝ → ℝ) (v ρ : ℝ × (ℝ × ℝ) → ℝ) where
  a_measurable : Measurable a
  moment_measurable : Measurable M
  drift_measurable : Measurable b
  eta_measurable : Measurable η
  variance_measurable : Measurable v
  correlation_measurable : Measurable ρ
  a_regular : UniformSpatialCoefficient T (fun z => a (z.1,z.2.1))
  variance_regular : UniformSpatialCoefficient T v
  eta_regular : UniformSpatialCoefficient T (fun z => η (z.1,z.2.2))
  correlation_regular : UniformSpatialCoefficient T ρ
  a_positive : UniformSpatialPositive T (fun z => a (z.1,z.2.1))
  variance_positive : UniformSpatialPositive T v
  eta_positive : UniformSpatialPositive T (fun z => η (z.1,z.2.2))
  moment_positive : ∀ t ∈ Icc 0 T, ∀ x, 0 < M (t,x)
  log_moment : LocalLogMomentLipschitz T M
  factor_drift : LocalOneSidedFactorDrift T b
  rhoMax : ℝ
  rhoMax_nonneg : 0 ≤ rhoMax
  rhoMax_lt_one : rhoMax < 1
  correlation_bound : ∀ t ∈ Icc 0 T, ∀ z, |ρ (t,z)| ≤ rhoMax

variable {T : ℝ} {a M b η : ℝ × ℝ → ℝ} {v ρ : ℝ × (ℝ × ℝ) → ℝ}

/-- The price equation specified by (15.1). -/
def FixedMomentRegularity.price (r : FixedMomentRegularity T a M b η v ρ) : TwoDriverScalarCoefficients :=
  fixedMomentLogPrice a M v r.a_measurable r.moment_measurable r.variance_measurable

/-- The factor equation specified by (15.1). -/
def FixedMomentRegularity.factor (r : FixedMomentRegularity T a M b η v ρ) : TwoDriverScalarCoefficients :=
  fixedMomentFactor b η ρ r.drift_measurable r.eta_measurable r.correlation_measurable

theorem FixedMomentRegularity.localBounds (r : FixedMomentRegularity T a M b η v ρ) :
    PlanarLocalOneSidedBounds T r.price r.factor :=
  fixedMoment_local_one_sided_bounds a M b η v ρ r.a_measurable r.moment_measurable
    r.drift_measurable r.eta_measurable r.variance_measurable r.correlation_measurable
    r.a_regular r.variance_regular r.eta_regular r.correlation_regular r.a_positive
    r.variance_positive r.log_moment r.factor_drift r.rhoMax_lt_one r.correlation_bound

namespace OriginalLSVCoefficientValues

variable {d : OriginalLSVCoefficientValues} {hT : 0 < d.T}

/-- The correlated weak log-price and factor equation before the price-first rotation. -/
structure FixedMomentCorrelatedSolution (d : OriginalLSVCoefficientValues) (hT : 0 ≤ d.T)
    (a M b η : ℝ × ℝ → ℝ) (v ρ : ℝ × (ℝ × ℝ) → ℝ)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X : Ω → VectorPath d.T) where
  filtration : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω)
  adapted : StronglyAdapted filtration (fun t w => X w t)
  A : Ω → C(Icc (0 : ℝ) d.T, ℝ)
  B : Ω → C(Icc (0 : ℝ) d.T, ℝ)
  price_brownian : FiniteHorizonBrownian d.T hT μ filtration (fun t w => A w t)
  factor_brownian : FiniteHorizonBrownian d.T hT μ filtration (fun t w => B w t)
  cross : Martingale (fun t w => A w t*B w t -
    d.bracketDensityPrimitive (d.progressiveRealExtension hT (fun s z => ρ (s.val,X z s))) t w) filtration μ
  J : Ω → C(Icc (0 : ℝ) d.T, ℝ)
  K : Ω → C(Icc (0 : ℝ) d.T, ℝ)
  price_integral : d.IsContinuousLocalUnitClockItoIntegral hT μ filtration (fun t w => A w t)
    (d.progressiveRealExtension hT (fun t w => Real.sqrt (fixedMomentVariance a M v (t.val,X w t)))) J
  factor_integral : d.IsContinuousLocalUnitClockItoIntegral hT μ filtration (fun t w => B w t)
    (d.progressiveRealExtension hT (fun t w => η (t.val,(X w t).2))) K
  equations : ∀ᵐ w ∂μ, ∀ t : Icc (0 : ℝ) d.T,
    (X w t).1 = (X w ⟨0,le_rfl,hT⟩).1 + J w t +
      planarPathCoefficientIntegral (fun z => -fixedMomentVariance a M v z/2) d.T hT t.val (X w) ∧
    (X w t).2 = (X w ⟨0,le_rfl,hT⟩).2 + K w t +
      planarPathCoefficientIntegral (fun z => b (z.1,z.2.2)) d.T hT t.val (X w)

set_option maxHeartbeats 3200000 in
/-- The planar strong realization in Proposition 15.1 preserves the
entire weak state law and its conditional variance. The shared initial law
can be deterministic or any prescribed joint distribution. -/
theorem proposition151_strong_realization
    (r : FixedMomentRegularity d.T a M b η v ρ)
    {Ω₀ : Type*} [MeasurableSpace Ω₀] (μ : Measure Ω₀) [IsProbabilityMeasure μ]
    (X : Ω₀ → VectorPath d.T) (S : d.FixedMomentCorrelatedSolution hT.le a M b η v ρ μ X)
    (hCal : HasConditionalPriceCalibration hT.le μ X M v)
    {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
    (𝒢 : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (Z : Ω → (ℝ × ℝ) × VectorPath d.T) (hZ : Measurable Z)
    (hZ₀ : Measurable[𝒢 ⟨0,le_rfl,hT.le⟩] (fun w => (Z w).1))
    (hZw : ∀ t, Measurable[𝒢 t] (fun w => (Z w).2 t))
    (hZind : ∀ s t, s ≤ t → Indep (𝒢 s)
      (MeasurableSpace.comap (fun w => (Z w).2 t-(Z w).2 s) inferInstance) ν)
    (hZinit : IdentDistrib (fun w => X w ⟨0,le_rfl,hT.le⟩) (fun w => (Z w).1) μ ν)
    (hZlaw : ∀ (s t : Icc (0 : ℝ) d.T) (hst : s ≤ t),
      let δ : ℝ≥0 := ⟨t.val-s.val,sub_nonneg.mpr hst⟩
      HasLaw (fun w => (Z w).2 t-(Z w).2 s) ((gaussianReal 0 δ).prod (gaussianReal 0 δ)) ν)
    (hZU : FiniteHorizonBrownian d.T hT.le ν 𝒢 (fun t w => ((Z w).2 t).1))
    (hZV : FiniteHorizonBrownian d.T hT.le ν 𝒢 (fun t w => ((Z w).2 t).2)) :
    ∃ G : (ℝ × ℝ) × VectorPath d.T → VectorPath d.T, Measurable G ∧
      let Y := G ∘ Z
      let 𝒢c := relativeCompletedFiltration ν 𝒢
      IdentDistrib X Y μ ν ∧
      (∀ᵐ w ∂ν, Y w ⟨0,le_rfl,hT.le⟩ = (Z w).1) ∧
      StronglyAdapted 𝒢c (fun t w => Y w t) ∧
      d.HasTwoDriverCoordinate hT.le r.price Prod.fst ν 𝒢c Y
        (fun t w => ((Z w).2 t).1) (fun t w => ((Z w).2 t).2) ∧
      d.HasTwoDriverCoordinate hT.le r.factor Prod.snd ν 𝒢c Y
        (fun t w => ((Z w).2 t).1) (fun t w => ((Z w).2 t).2) ∧
      HasConditionalPriceCalibration hT.le ν Y M v := by
  obtain ⟨W,_,hU,hV,hpair,hp,hf⟩ := d.arbitrary_fixedMoment_price_first_rotation (hT := hT)
    a M b η v ρ r.a_measurable r.moment_measurable r.drift_measurable r.eta_measurable
    r.variance_measurable r.correlation_measurable r.rhoMax r.rhoMax_nonneg r.rhoMax_lt_one
    r.correlation_bound μ S.filtration X S.adapted S.A S.B S.price_brownian S.factor_brownian
    S.cross S.J S.K S.price_integral S.factor_integral S.equations
  let ℱc := relativeCompletedFiltration μ S.filtration
  have hXa (t : Icc (0 : ℝ) d.T) : Measurable[ℱc t] (fun w => X w t) :=
    ((S.adapted t).mono (le_relativeCompletedFiltration μ S.filtration t)).measurable
  have hXm : Measurable X := ContinuousMap.measurable_iff_eval.2 (fun t => (hXa t).mono (ℱc.le t) le_rfl)
  obtain ⟨G,hG,hπ,hi,hpast,hp',hf'⟩ := d.twoDriver_strong_realization_of_local_one_sided (hT := hT)
    r.price r.factor μ ℱc X W hXa hU hV (fun s t hst => (hpair s t hst).1)
    (fun s t hst => (hpair s t hst).2) hp hf r.localBounds ν 𝒢 Z hZ hZ₀ hZw hZind hZinit hZlaw hZU hZV
  have hWm : Measurable W := ContinuousMap.measurable_iff_eval.2 (fun t =>
    ((hU.stronglyAdapted t).mono (ℱc.le t)).measurable.prodMk
      (((hV.stronglyAdapted t).mono (ℱc.le t)).measurable))
  have hlaw : IdentDistrib X (G ∘ Z) μ ν := by
    refine ⟨hXm.aemeasurable,(hG.comp hZ).aemeasurable,?_⟩
    have hm := congrArg (Measure.map (Prod.fst : JointFactorPaths d.T → VectorPath d.T)) hπ.map_eq
    change (ν.map (fun w => (G (Z w),(Z w).2))).map Prod.fst =
      (μ.map (fun w => (X w,W w))).map Prod.fst at hm
    calc
      μ.map X = (μ.map (fun w => (X w,W w))).map Prod.fst :=
        (Measure.map_map measurable_fst (hXm.prodMk hWm)).symm
      _ = (ν.map (fun w => (G (Z w),(Z w).2))).map Prod.fst := hm.symm
      _ = ν.map (G ∘ Z) := Measure.map_map measurable_fst ((hG.comp hZ).prodMk hZ.snd)
  have ha : StronglyAdapted (relativeCompletedFiltration ν 𝒢) (fun t w => G (Z w) t) :=
    fun t => (((jointFactor_state_eval_measurable t).mono (le_relativeCompletedFiltration _ _ t) le_rfl).comp
      (hpast t)).stronglyMeasurable
  exact ⟨G,hG,hlaw,hi.mono (fun _ hw => congrArg Prod.fst hw),ha,hp',hf',
    hCal.congr_path_law hT.le hXm (hG.comp hZ) hlaw r.moment_measurable r.variance_measurable⟩

/-- Two realizations of (15.1) on the same Brownian basis with the same
random initial state are indistinguishable. -/
theorem _root_.DufetelleMath.MathematicalFinance.fixed_conditional_moment_pathwise_uniqueness
    (r : FixedMomentRegularity d.T a M b η v ρ)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (X Y W : Ω → VectorPath d.T)
    (hX : StronglyAdapted ℱ (fun t w => X w t))
    (hY : StronglyAdapted ℱ (fun t w => Y w t))
    (hU : FiniteHorizonBrownian d.T hT.le μ ℱ (fun t w => (W w t).1))
    (hV : FiniteHorizonBrownian d.T hT.le μ ℱ (fun t w => (W w t).2))
    (hpair : ∀ (s t : Icc (0 : ℝ) d.T) (hst : s ≤ t),
      let δ : ℝ≥0 := ⟨t.val-s.val,sub_nonneg.mpr hst⟩
      Indep (ℱ s) (MeasurableSpace.comap (fun w => W w t-W w s) inferInstance) μ ∧
        HasLaw (fun w => W w t-W w s) ((gaussianReal 0 δ).prod (gaussianReal 0 δ)) μ)
    (hXp : d.HasTwoDriverCoordinate hT.le r.price Prod.fst μ ℱ X (fun t w => (W w t).1) (fun t w => (W w t).2))
    (hXf : d.HasTwoDriverCoordinate hT.le r.factor Prod.snd μ ℱ X (fun t w => (W w t).1) (fun t w => (W w t).2))
    (hYp : d.HasTwoDriverCoordinate hT.le r.price Prod.fst μ ℱ Y (fun t w => (W w t).1) (fun t w => (W w t).2))
    (hYf : d.HasTwoDriverCoordinate hT.le r.factor Prod.snd μ ℱ Y (fun t w => (W w t).1) (fun t w => (W w t).2))
    (hinit : ∀ᵐ w ∂μ, X w ⟨0,le_rfl,hT.le⟩ = Y w ⟨0,le_rfl,hT.le⟩) :
    X =ᵐ[μ] Y := by
  have hcU (w : Ω) : Continuous (fun t => (W w t).1) := continuous_fst.comp (W w).continuous
  have hcV (w : Ω) : Continuous (fun t => (W w t).2) := continuous_snd.comp (W w).continuous
  have hUV := brownian_product_martingale_of_vector_increments μ ℱ
    (fun t w => (W w t).1) (fun t w => (W w t).2) hU hV hpair
  exact planar_pathwise_unique_of_local_one_sided (hT := hT)
    (relativeCompletedFiltration_idempotent μ ℱ) r.price r.factor r.localBounds X Y
    (fun t => (hX t).mono (le_relativeCompletedFiltration μ ℱ t))
    (fun t => (hY t).mono (le_relativeCompletedFiltration μ ℱ t)) _ _ hU.relativeCompleted
    hV.relativeCompleted hcU hcV (martingale_relativeCompleted_of_isFiniteMeasure μ ℱ _ hUV)
    (hXp.relativeCompleted (hT := hT) hX hU hV hcU hcV)
    (hYp.relativeCompleted (hT := hT) hY hU hV hcU hcV)
    (hXf.relativeCompleted (hT := hT) hX hU hV hcU hcV)
    (hYf.relativeCompleted (hT := hT) hY hU hV hcU hcV) hinit

/-- At fixed coefficients the initial joint law determines the entire path
law, also when the weak solutions are given with correlated noises. -/
theorem proposition151_uniqueness_in_law
    (r : FixedMomentRegularity d.T a M b η v ρ)
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (μ : Measure Ω) (ν : Measure Ω') [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (X : Ω → VectorPath d.T) (Y : Ω' → VectorPath d.T)
    (S : d.FixedMomentCorrelatedSolution hT.le a M b η v ρ μ X)
    (S' : d.FixedMomentCorrelatedSolution hT.le a M b η v ρ ν Y)
    (hinit : IdentDistrib (fun w => X w ⟨0,le_rfl,hT.le⟩) (fun w => Y w ⟨0,le_rfl,hT.le⟩) μ ν) :
    IdentDistrib X Y μ ν := by
  obtain ⟨W,_,hU,hV,hinc,hp,hf⟩ := d.arbitrary_fixedMoment_price_first_rotation (hT := hT)
    a M b η v ρ r.a_measurable r.moment_measurable r.drift_measurable r.eta_measurable
    r.variance_measurable r.correlation_measurable r.rhoMax r.rhoMax_nonneg r.rhoMax_lt_one
    r.correlation_bound μ S.filtration X S.adapted S.A S.B S.price_brownian S.factor_brownian
    S.cross S.J S.K S.price_integral S.factor_integral S.equations
  obtain ⟨W',_,hU',hV',hinc',hp',hf'⟩ := d.arbitrary_fixedMoment_price_first_rotation (hT := hT)
    a M b η v ρ r.a_measurable r.moment_measurable r.drift_measurable r.eta_measurable
    r.variance_measurable r.correlation_measurable r.rhoMax r.rhoMax_nonneg r.rhoMax_lt_one
    r.correlation_bound ν S'.filtration Y S'.adapted S'.A S'.B S'.price_brownian S'.factor_brownian
    S'.cross S'.J S'.K S'.price_integral S'.factor_integral S'.equations
  exact d.twoDriver_path_law_unique_of_local_one_sided (hT := hT) r.price r.factor r.localBounds μ ν
    (relativeCompletedFiltration μ S.filtration) (relativeCompletedFiltration ν S'.filtration)
    X W Y W' (fun t => ((S.adapted t).mono (le_relativeCompletedFiltration μ _ t)).measurable)
    (fun t => ((S'.adapted t).mono (le_relativeCompletedFiltration ν _ t)).measurable)
    hU hV hU' hV' hinc hinc' hp hf hp' hf' hinit

end OriginalLSVCoefficientValues
end LSV
