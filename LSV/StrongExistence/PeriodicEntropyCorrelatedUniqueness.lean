/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.PeriodicEntropyPathLaw

/-! Section 15.9: path-law uniqueness for an entropy-admissible weak
solution driven by the original correlated Brownian motions. -/

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ContDiff

noncomputable section


namespace LSV.ClassicalCalibratedPeriodicSolution

variable {d : ℝ → PeriodicLSVCoefficients} {T Lx Ly : ℝ}
  (p : ClassicalCalibratedPeriodicSolution d T Lx Ly) (hT : 0 < T)
  [hx : Fact (0 < Lx)] [hy : Fact (0 < Ly)]
  (perX : ∀ t ∈ Icc 0 T, (d t).Lx = Lx) (perY : ∀ t ∈ Icc 0 T, (d t).Ly = Ly)
  (hd : SmoothPeriodicCoefficientFamily d T) (hj : ContinuousSpatialJet p.density T Lx Ly)
  {ρmax : ℝ} (hρmax : ρmax < 1) (hρ : ∀ t ∈ Icc 0 T, ∀ z, |(d t).rho z| ≤ ρmax)

variable (c : ClassicalComparatorTorusCoefficients p hT.le) (P : ProbabilityMeasure (VectorPath T))
  (hP : HasComparatorTorusEquation hT c P)
  {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
  (ℱ : Filtration (Icc (0 : ℝ) T) (inferInstance : MeasurableSpace Ω))
  (Y : Ω → C(Icc (0 : ℝ) T, AddCircle Lx × AddCircle Ly))
  (hY : ∀ t, Measurable[ℱ t] (fun w => Y w t))
  (N : ℝ × AddCircle Lx → ℝ) (hN : Measurable N)
  (A B J K : Ω → C(Icc (0 : ℝ) T, ℝ))
  (hA : FiniteHorizonBrownian T hT.le μ ℱ (fun t w => A w t))
  (hB : FiniteHorizonBrownian T hT.le μ ℱ (fun t w => B w t))

variable
  (hAB : Martingale (fun (t : Icc (0 : ℝ) T) w => A w t*B w t - (horizonRecord T).bracketDensityPrimitive
    ((horizonRecord T).progressiveRealExtension hT.le (fun s z => c.ρ (s.val,Y z s))) t w) ℱ μ)
  (hJ : (horizonRecord T).IsContinuousLocalUnitClockItoIntegral hT.le μ ℱ (fun t w => A w t)
    ((horizonRecord T).progressiveRealExtension hT.le (fun t w =>
      (torusFixedMomentLogPrice c.a N c.v c.a_measurable hN c.v_measurable).diffusion₁ (t.val,Y w t))) J)
  (hK : (horizonRecord T).IsContinuousLocalUnitClockItoIntegral hT.le μ ℱ (fun t w => B w t)
    ((horizonRecord T).progressiveRealExtension hT.le (fun t w => c.η (t.val,(Y w t).2))) K)
  (hEq : ∀ᵐ w ∂μ, ∀ t : Icc (0 : ℝ) T,
    (Y w t).1 = (Y w ⟨0,le_rfl,hT.le⟩).1 + (J w t : AddCircle Lx) +
      (↑(∫ s in Ioc 0 t.val,(torusFixedMomentLogPrice c.a N c.v c.a_measurable hN c.v_measurable).drift
        (s,Y w (scalarTimeClamp T hT.le s))) : AddCircle Lx) ∧
    (Y w t).2 = (Y w ⟨0,le_rfl,hT.le⟩).2 + (K w t : AddCircle Ly) +
      (↑(∫ s in Ioc 0 t.val,c.b (s,(Y w (scalarTimeClamp T hT.le s)).2)) : AddCircle Ly))
  (hcal : HasTorusConditionalPriceCalibration hT.le μ Y N c.v)

include perX perY hd hj hP hY hN hA hB hAB hJ hK hEq hcal hρmax hρ in
set_option maxHeartbeats 5500000 in
/-- If the one-time laws are identified, the moments agree on occupation
and the weak law solves the regular frozen equation on its original paths. -/
theorem comparator_correlated_path_law_eq
    (hlaw : ∀ t : Icc (0 : ℝ) T, IdentDistrib (fun w => torusPathProjection Lx Ly w t)
      (fun w => Y w t) (P : Measure _) μ) :
    IdentDistrib (torusPathProjection Lx Ly) Y (P : Measure _) μ := by
  let D := horizonRecord T
  let Cn := torusFixedMomentLogPrice c.a N c.v c.a_measurable hN c.v_measurable
  let r := p.comparatorFixedMomentRegularity hT perX perY hd hj c hρmax hρ
  let F := torusFixedMomentFactor c.b c.η c.ρ c.b_measurable c.eta_measurable c.rho_measurable
  let C := torusFixedMomentLogPrice c.a c.M c.v c.a_measurable c.M_measurable c.v_measurable
  let X := torusPathProjection (T := T) Lx Ly
  let ν := (P : Measure (VectorPath T))
  let ℒ₀ := planarNaturalPathFiltration T
  let ℒ₁ := relativeCompletedFiltration ν ℒ₀
  let ℒ := relativeCompletedFiltration ν ℒ₁
  let ℱc := relativeCompletedFiltration μ ℱ
  obtain ⟨W,hW₁,hW₂,hWinc,hXp,hXf,hXcal⟩ := hP
  have hX (t : Icc (0 : ℝ) T) : Measurable[ℒ t] (fun w => X w t) := by
    have H : Measurable[ℒ₀ t] (fun w : VectorPath T => w t) :=
      (Filtration.stronglyAdapted_natural
        (u := fun s (w : VectorPath T) => w s)
        (fun s => (by fun_prop : Continuous (fun w : VectorPath T => w s)).stronglyMeasurable) t).measurable
    exact ((rectangularTorusPoint_continuous Lx Ly).measurable.comp H).mono
      ((le_relativeCompletedFiltration ν ℒ₀ t).trans (le_relativeCompletedFiltration ν ℒ₁ t)) le_rfl
  have hYm : Measurable Y := ContinuousMap.measurable_iff_eval.2 (fun t => (hY t).mono (ℱ.le t) le_rfl)
  have he := torus_conditional_moments_agree_on_occupation hT.le
    (torusPathProjection_measurable Lx Ly) hYm (ae_of_all _ (fun t => hlaw (scalarTimeClamp T hT.le t)))
    c.M_measurable hN c.v_measurable hXcal hcal
  let Z (g : ℝ × (AddCircle Lx × AddCircle Ly) → ℝ) (t : Icc (0 : ℝ) T) (w : Ω) := g (t.val,Y w t)
  have hYa : StronglyAdapted ℱ (fun t w => Y w t) := fun t => (hY t).stronglyMeasurable
  have hpg (g : ℝ × (AddCircle Lx × AddCircle Ly) → ℝ) (hg : Measurable g) :
      IsStronglyProgressive ℱ (Z g) := by
    have H := hYa.isStronglyProgressive_of_continuous (fun w => (Y w).continuous)
    intro t
    exact (hg.comp ((measurable_subtype_coe.comp (measurable_subtype_coe.comp measurable_fst)).prodMk
      (H t).measurable)).stronglyMeasurable
  have hJc := hJ.relativeCompleted (hT := hT) hA (fun w => (A w).continuous)
    (hpg _ Cn.diffusion₁_measurable)
  have hη : Measurable (fun z : ℝ × (AddCircle Lx × AddCircle Ly) => c.η (z.1,z.2.2)) :=
    c.eta_measurable.comp (measurable_fst.prodMk measurable_snd.snd)
  have hKc := hK.relativeCompleted (hT := hT) hB (fun w => (B w).continuous) (hpg _ hη)
  have hJ' := hJc.congr_integrand_occupation_ae (relativeCompletedFiltration_idempotent μ ℱ)
    (D.progressiveRealExtension_measurable hT.le ℱ _ (hpg _ C.diffusion₁_measurable))
    (show ∀ᵐ w ∂μ, (fun s => D.progressiveRealExtension hT.le (Z Cn.diffusion₁) s w) =ᵐ[volume.restrict (Ioc 0 T)]
      fun s => D.progressiveRealExtension hT.le (Z C.diffusion₁) s w from by
      filter_upwards [he] with w hw
      filter_upwards [hw,ae_restrict_mem measurableSet_Ioc] with s hWs hs
      change Cn.diffusion₁ ((scalarTimeClamp T hT.le s).val,Y w (scalarTimeClamp T hT.le s)) =
        C.diffusion₁ ((scalarTimeClamp T hT.le s).val,Y w (scalarTimeClamp T hT.le s))
      rw [scalarTimeClamp_value T hT.le s (Ioc_subset_Icc_self hs)]
      exact congrArg (fun m => Real.sqrt (c.a (s,(Y w (scalarTimeClamp T hT.le s)).1)*
        c.v (s,Y w (scalarTimeClamp T hT.le s))/m)) hWs.symm)
  have hEq' : ∀ᵐ w ∂μ, ∀ t,
      (Y w t).1 = (Y w ⟨0,le_rfl,hT.le⟩).1 + (J w t : AddCircle Lx) +
        (↑(∫ s in Ioc 0 t.val,C.drift (s,Y w (scalarTimeClamp T hT.le s))) : AddCircle Lx) ∧
      (Y w t).2 = (Y w ⟨0,le_rfl,hT.le⟩).2 + (K w t : AddCircle Ly) +
        (↑(∫ s in Ioc 0 t.val,c.b (s,(Y w (scalarTimeClamp T hT.le s)).2)) : AddCircle Ly) := by
    filter_upwards [hEq,he] with w hw hMw t
    have hd : (∫ s in Ioc 0 t.val,Cn.drift (s,Y w (scalarTimeClamp T hT.le s))) =
        ∫ s in Ioc 0 t.val,C.drift (s,Y w (scalarTimeClamp T hT.le s)) := by
      apply integral_congr_ae
      exact (ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right t.2.2) hMw).mono
        (fun s he => congrArg (fun m => -(c.a (s,(Y w (scalarTimeClamp T hT.le s)).1)*
          c.v (s,Y w (scalarTimeClamp T hT.le s))/m)/2) he.symm)
    have hp := (hw t).1
    change (Y w t).1 = (Y w ⟨0,le_rfl,hT.le⟩).1 + (J w t : AddCircle Lx) +
      (↑(∫ s in Ioc 0 t.val,Cn.drift (s,Y w (scalarTimeClamp T hT.le s))) : AddCircle Lx) at hp
    rw [hd] at hp
    exact ⟨hp,(hw t).2⟩
  have hYc (t : Icc (0 : ℝ) T) : Measurable[ℱc t] (fun w => Y w t) :=
    (hY t).mono (le_relativeCompletedFiltration μ ℱ t) le_rfl
  have hABc := martingale_relativeCompleted_of_isFiniteMeasure μ ℱ _ hAB
  obtain ⟨V,_,hV₁,hV₂,hVinc,hYp,hYf⟩ := D.periodic_correlated_price_first_rotation (hT := hT)
    c.a c.M c.b c.η c.v c.ρ c.a_measurable c.M_measurable c.b_measurable c.eta_measurable
    c.v_measurable c.rho_measurable r μ ℱc Y hYc A B J K hA.relativeCompleted hB.relativeCompleted
    hABc hJ' hKc hEq'
  exact D.periodic_twoDriver_uniqueness_in_law (hT := hT) C F r.localBounds ν μ
    ℒ (relativeCompletedFiltration μ ℱc) X W Y V hX
    (fun t => (hYc t).mono (le_relativeCompletedFiltration μ ℱc t) le_rfl)
    hW₁ hW₂ hV₁ hV₂ hWinc hVinc hXp hXf hYp hYf (hlaw ⟨0,le_rfl,hT.le⟩)

include perX perY hd hj hP hY hN hA hB hAB hJ hK hEq hcal hρmax hρ in
/-- The selected classical comparator and any entropy-admissible weak
solution with the same initial joint density have the same path law. -/
theorem comparator_entropy_path_law_eq
    (hlaw : ∀ t : Icc (0 : ℝ) T, P.map (fun x => rectangularTorusPoint Lx Ly (x t)) =
      (p.cellLaw t.val t.2).map (rectangularTorusPoint Lx Ly))
    (p₁ : PeriodicFisherDensity T Lx Ly)
    {a₀ a₁ v₀ v₁ : ℝ} (ha₀ : 0 < a₀) (hv₀ : 0 < v₀)
    (ha : ∀ tx ∈ Icc 0 T ×ˢ Icc 0 Lx, (d tx.1).a tx.2 ∈ Icc a₀ a₁)
    (hv : ∀ᵐ w : ℝ × (ℝ × ℝ) ∂activeRectMeasure T Lx Ly, (d w.1).V w.2 ∈ Icc v₀ v₁)
    (p₀ : ℝ × ℝ → ℝ) (i₀ : Integrable p₀ (rectangleMeasure Lx Ly))
    (hAd : p₁.HasOwnConditionalEntropyBound d p₀)
    (hw : let q := fun tx : ℝ × ℝ => marginal Ly (fun z => p₁.density (tx.1,z)) tx.2
      TestsPeriodicForward T Lx Ly p₁.density p₀
        (p₁.forwardFluxes d (p₁.varianceMoment (fun w => (d w.1).V w.2) q)))
    (hinit : p₀ =ᵐ[rectangleMeasure Lx Ly] fun z => p.density (0,z))
    (hDensity : ∀ᵐ t ∂activeTimeMeasure T,
      μ.map (fun w => Y w (scalarTimeClamp T hT.le t)) = ((rectangleMeasure Lx Ly).withDensity
        (fun z => ENNReal.ofReal (p₁.density (t,z)))).map (rectangularTorusPoint Lx Ly)) :
    IdentDistrib (torusPathProjection Lx Ly) Y (P : Measure _) μ := by
  let X := torusPathProjection (T := T) Lx Ly
  let ν := (P : Measure (VectorPath T))
  have hYm : Measurable Y := ContinuousMap.measurable_iff_eval.2 (fun t => (hY t).mono (ℱ.le t) le_rfl)
  have hc : ∀ᵐ w : ℝ × (ℝ × ℝ) ∂activeRectMeasure T Lx Ly, |(d w.1).rho w.2| ≤ ρmax :=
    (active_rect_ae_cylinder T Lx Ly).mono (fun w hw => hρ w.1 hw.1 w.2)
  have hlaw' : ∀ᵐ t ∂activeTimeMeasure T,
      μ.map (fun w => Y w (scalarTimeClamp T hT.le t)) = ((rectangleMeasure Lx Ly).withDensity
        (fun z => ENNReal.ofReal (p₁.density (t,z)))).map (rectangularTorusPoint Lx Ly) ∧
      ν.map (fun w => X w (scalarTimeClamp T hT.le t)) = ((rectangleMeasure Lx Ly).withDensity
        (fun z => ENNReal.ofReal (p.density (t,z)))).map (rectangularTorusPoint Lx Ly) := by
    filter_upwards [hDensity,ae_restrict_mem measurableSet_Ioc] with t hD ht
    let u := scalarTimeClamp T hT.le t
    have hu : u.val = t := scalarTimeClamp_value T hT.le t (Ioc_subset_Icc_self ht)
    refine ⟨hD,?_⟩
    have H := congrArg (fun R : ProbabilityMeasure (AddCircle Lx × AddCircle Ly) => R.val) (hlaw u)
    change ν.map (fun w => X w u) =
      ((rectangleMeasure Lx Ly).withDensity (fun z => ENNReal.ofReal (p.density (u.val,z)))).map
        (rectangularTorusPoint Lx Ly) at H
    simpa only [hu] using H
  have he := p.comparator_time_laws_of_entropy p₁ hT hx.out hy.out perX perY hd hj
    ha₀ hv₀ hρmax ha hv hc p₀ i₀ hAd hw hinit μ ν Y X hYm (torusPathProjection_measurable Lx Ly) hlaw'
  exact p.comparator_correlated_path_law_eq hT perX perY hd hj hρmax hρ c P hP
    μ ℱ Y hY N hN A B J K hA hB hAB hJ hK hEq hcal (fun t => (he t).symm)

end LSV.ClassicalCalibratedPeriodicSolution
