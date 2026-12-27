/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.PlanarEquationRestart
import LSV.StrongExistence.TriangularLogRealization
import LSV.StrongExistence.TriangularRestartEnergy
import LSV.StrongExistence.PriceMarginalRepresentative
import LSV.StrongExistence.FixedMomentCalibrationLaw

/-! The positive-time triangular problem on the original weak basis.
The Brownian increments, integrals and both state coordinates are
restrictions of those of the selected weak solution. -/

open MeasureTheory ProbabilityTheory Set Filter

noncomputable section

namespace LSV.OriginalLSVCoefficientValues

variable {d : OriginalLSVCoefficientValues} {hT : 0 < d.T}

set_option backward.isDefEq.respectTransparency false in
/-- Translate the original logarithmic weak solution to a positive-time
restart on its own probability space, with the original joint state at
the restart as initial value. -/
theorem triangular_log_equations_restart
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (X : Ω → VectorPath d.T) (hX : ∀ t, Measurable[ℱ t] (fun w => X w t))
    (a M b σ : ℝ × ℝ → ℝ) (v ρ : ℝ × (ℝ × ℝ) → ℝ)
    (ha : Measurable a) (hM : Measurable M) (hσ : Measurable σ) (hv : Measurable v) (hρ : Measurable ρ)
    (R : ℝ) (hR : ∀ t ∈ Icc 0 d.T, ∀ z, |ρ (t,z)| ≤ R)
    (A B J L : Ω → C(Icc (0 : ℝ) d.T,ℝ))
    (hA : FiniteHorizonBrownian d.T hT.le μ ℱ (fun t w => A w t))
    (hB : FiniteHorizonBrownian d.T hT.le μ ℱ (fun t w => B w t))
    (hAB : Martingale (fun t w => A w t*B w t - d.bracketDensityPrimitive
      (d.progressiveRealExtension hT.le (fun s z => ρ (s.val,X z s))) t w) ℱ μ)
    (hJ : d.IsContinuousLocalUnitClockItoIntegral hT.le μ ℱ (fun t w => A w t)
      (d.progressiveRealExtension hT.le (fun t w => calibratedLogPriceVolatility a M v (t.val,X w t))) J)
    (hL : d.IsContinuousLocalUnitClockItoIntegral hT.le μ ℱ (fun t w => B w t)
      (d.progressiveRealExtension hT.le (fun t w => σ (t.val,(X w t).2))) L)
    (hEq : ∀ᵐ w ∂μ, ∀ t : Icc (0 : ℝ) d.T,
      (X w t).1 = (X w ⟨0,le_rfl,hT.le⟩).1 + planarPathCoefficientIntegral
        (calibratedLogPriceDrift a M v) d.T hT.le t.val (X w) + J w t ∧
      (X w t).2 = (X w ⟨0,le_rfl,hT.le⟩).2 +
        planarPathCoefficientIntegral (fun z => b (z.1,z.2.2)) d.T hT.le t.val (X w) + L w t)
    (hDrift : ∀ᵐ w ∂μ, IntegrableOn
      (fun s => b (s,(X w (scalarTimeClamp d.T hT.le s)).2)) (Ioc 0 d.T))
    (δ : ℝ) (hδ : 0 ≤ δ) (hδT : δ < d.T) :
    let e := d.scalarRestart δ ⟨hδ,hδT.le⟩
    let h₀ := sub_nonneg.mpr hδT.le
    let ℱ' := restartFiltration hδ (relativeCompletedFiltration μ ℱ)
    let X' := restartPlanarPath hδ ∘ X
    let A' := restartIntegralPath hδ hδT.le ∘ A
    let B' := restartIntegralPath hδ hδT.le ∘ B
    let J' := restartIntegralPath hδ hδT.le ∘ J
    let L' := restartIntegralPath hδ hδT.le ∘ L
    let a' := scalarTimeShiftCoefficient a δ
    let M' := scalarTimeShiftCoefficient M δ
    let b' := scalarTimeShiftCoefficient b δ
    let σ' := scalarTimeShiftCoefficient σ δ
    let v' := fun z : ℝ × (ℝ × ℝ) => v (δ+z.1,z.2)
    let ρ' := fun z : ℝ × (ℝ × ℝ) => ρ (δ+z.1,z.2)
    (∀ t, Measurable[ℱ' t] (fun w => X' w t)) ∧
    FiniteHorizonBrownian e.T h₀ μ ℱ' (fun t w => A' w t) ∧
    FiniteHorizonBrownian e.T h₀ μ ℱ' (fun t w => B' w t) ∧
    Martingale (fun t w => A' w t*B' w t - e.bracketDensityPrimitive
      (e.progressiveRealExtension h₀ (fun s z => ρ' (s.val,X' z s))) t w) ℱ' μ ∧
    e.IsContinuousLocalUnitClockItoIntegral h₀ μ ℱ' (fun t w => A' w t)
      (e.progressiveRealExtension h₀ (fun t w => calibratedLogPriceVolatility a' M' v' (t.val,X' w t))) J' ∧
    e.IsContinuousLocalUnitClockItoIntegral h₀ μ ℱ' (fun t w => B' w t)
      (e.progressiveRealExtension h₀ (fun t w => σ' (t.val,(X' w t).2))) L' ∧
    (∀ᵐ w ∂μ, ∀ t : Icc (0 : ℝ) e.T,
      (X' w t).1 = (X' w ⟨0,le_rfl,h₀⟩).1 + planarPathCoefficientIntegral
        (calibratedLogPriceDrift a' M' v') e.T h₀ t.val (X' w) + J' w t ∧
      (X' w t).2 = (X' w ⟨0,le_rfl,h₀⟩).2 +
        planarPathCoefficientIntegral (fun z => b' (z.1,z.2.2)) e.T h₀ t.val (X' w) + L' w t) ∧
    (∀ᵐ w ∂μ, IntegrableOn
      (fun s => b' (s,(X' w (scalarTimeClamp e.T h₀ s)).2)) (Ioc 0 e.T)) := by
  intro e h₀ ℱ' X' A' B' J' L' a' M' b' σ' v' ρ'
  let k := calibratedLogPriceVolatility a M v
  let c := calibratedLogPriceDrift a M v
  have hXa : StronglyAdapted ℱ (fun t w => X w t) := fun t => (hX t).stronglyMeasurable
  have hρp := adapted_path_coefficient_progressive ℱ X hXa ρ hρ
  have hkp := adapted_path_coefficient_progressive ℱ X hXa k
    (calibratedLogPriceVolatility_measurable a M v ha hM hv)
  have hσp := adapted_path_coefficient_progressive ℱ X hXa (fun z => σ (z.1,z.2.2))
    (hσ.comp (measurable_fst.prodMk measurable_snd.snd))
  have hX' (t : Icc (0 : ℝ) e.T) : Measurable[ℱ' t] (fun w => X' w t) :=
    (hX (restartTime hδ t)).mono (le_relativeCompletedFiltration μ ℱ _) le_rfl
  have hC := restart_correlated_brownian_pair (hT := hT) ℱ δ hδ hδT
    (fun t w => A w t) (fun t w => B w t) hA hB (fun t w => ρ (t.val,X w t)) hρp
    R (fun t w => hR _ t.2 _) hAB
  have hJ' := IsContinuousLocalUnitClockItoIntegral.restart (hT := hT) hJ hA (fun w => (A w).continuous) hkp δ hδ hδT
  have hL' := IsContinuousLocalUnitClockItoIntegral.restart (hT := hT) hL hB (fun w => (B w).continuous) hσp δ hδ hδT
  have hc : ∀ᵐ w ∂μ, IntegrableOn (fun s => c (s,X w (scalarTimeClamp d.T hT.le s))) (Ioc 0 d.T) := by
    filter_upwards [hJ.pathwise_energy (hT := hT)] with w hw
    apply (hw.neg.div_const 2).congr
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with s hs
    simp only [c,calibratedLogPriceDrift,progressiveRealExtension,Pi.neg_apply]
    rw [scalarTimeClamp_value d.T hT.le s (Ioc_subset_Icc_self hs)]
  have heX := restart_planar_coordinate_equation (hT := hT) δ hδ hδT X J Prod.fst c hc
    (hEq.mono (fun _ hw t => (hw t).1))
  have heY := restart_planar_coordinate_equation (hT := hT) δ hδ hδT X L Prod.snd
    (fun z => b (z.1,z.2.2)) hDrift (hEq.mono (fun _ hw t => (hw t).2))
  refine ⟨hX',hC.1,hC.2.1,hC.2.2,hJ',hL',?_,?_⟩
  · filter_upwards [heX,heY] with _ hx hy t
    exact ⟨hx t,hy t⟩
  · exact hDrift.mono (fun w hw => restart_planar_coefficient_integrable hδ hδT.le (X w)
      (fun z => b (z.1,z.2.2)) hw)

set_option backward.isDefEq.respectTransparency false in
/-- A new Borel version of the same conditional moment changes neither
the actual log-price integral nor its drift, on the given weak basis. -/
theorem triangular_log_price_change_representative
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (hℱ : relativeCompletedFiltration μ ℱ = ℱ)
    (X : Ω → VectorPath d.T) (hX : ∀ t, Measurable[ℱ t] (fun w => X w t))
    (A : Icc (0 : ℝ) d.T → Ω → ℝ) (J : Ω → C(Icc (0 : ℝ) d.T,ℝ))
    (a M N : ℝ × ℝ → ℝ) (v : ℝ × (ℝ × ℝ) → ℝ)
    (ha : Measurable a) (hM : Measurable M) (hN : Measurable N) (hv : Measurable v)
    (hMarg : ∀ᵐ s ∂volume.restrict (Ioc 0 d.T),
      (μ.map (fun w => (X w (scalarTimeClamp d.T hT.le s)).1)).AbsolutelyContinuous volume)
    (he : ∀ᵐ s ∂volume.restrict (Ioc 0 d.T), ∀ᵐ x ∂volume, M (s,x) = N (s,x))
    (hJ : d.IsContinuousLocalUnitClockItoIntegral hT.le μ ℱ A
      (d.progressiveRealExtension hT.le (fun t w => calibratedLogPriceVolatility a M v (t.val,X w t))) J)
    (hEq : ∀ᵐ w ∂μ, ∀ t : Icc (0 : ℝ) d.T,
      (X w t).1 = (X w ⟨0,le_rfl,hT.le⟩).1 + planarPathCoefficientIntegral
        (calibratedLogPriceDrift a M v) d.T hT.le t.val (X w) + J w t)
    (hCal : HasConditionalPriceCalibration hT.le μ X M v) :
    d.IsContinuousLocalUnitClockItoIntegral hT.le μ ℱ A
      (d.progressiveRealExtension hT.le (fun t w => calibratedLogPriceVolatility a N v (t.val,X w t))) J ∧
    (∀ᵐ w ∂μ, ∀ t : Icc (0 : ℝ) d.T,
      (X w t).1 = (X w ⟨0,le_rfl,hT.le⟩).1 + planarPathCoefficientIntegral
        (calibratedLogPriceDrift a N v) d.T hT.le t.val (X w) + J w t) ∧
    HasConditionalPriceCalibration hT.le μ X N v := by
  let ξ := volume.restrict (Ioc 0 d.T)
  let Y := fun s w => (X w (scalarTimeClamp d.T hT.le s)).1
  have hXm : Measurable X := ContinuousMap.measurable_iff_eval.2 (fun t => (hX t).mono (ℱ.le t) le_rfl)
  have hY : Measurable (fun z : ℝ × Ω => Y z.1 z.2) :=
    (continuous_eval.measurable.comp
      ((hXm.comp measurable_snd).prodMk ((scalarTimeClamp d.T hT.le).continuous.measurable.comp
        measurable_fst))).fst
  have hMe : M =ᵐ[ξ.prod volume] N :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hM hN)).2 he
  have heY := price_marginal_representatives_agree μ ξ Y hY hMarg M N hM hN hMe
  let k := calibratedLogPriceVolatility a M v
  let k' := calibratedLogPriceVolatility a N v
  have hXa : StronglyAdapted ℱ (fun t w => X w t) := fun t => (hX t).stronglyMeasurable
  have hk'p := adapted_path_coefficient_progressive ℱ X hXa k'
    (calibratedLogPriceVolatility_measurable a N v ha hN hv)
  have hk'm := d.progressiveRealExtension_measurable hT.le ℱ _ hk'p
  have hk : ∀ᵐ w ∂μ, ∀ᵐ s ∂ξ, k (s,X w (scalarTimeClamp d.T hT.le s)) =
      k' (s,X w (scalarTimeClamp d.T hT.le s)) := by
    filter_upwards [heY] with w hw
    exact hw.mono (fun s hs => by
      change M (s,(X w (scalarTimeClamp d.T hT.le s)).1) =
        N (s,(X w (scalarTimeClamp d.T hT.le s)).1) at hs
      simp only [k,k',calibratedLogPriceVolatility,hs])
  have hkExt : ∀ᵐ w ∂μ, ∀ᵐ s ∂ξ,
      d.progressiveRealExtension hT.le (fun t z => k (t.val,X z t)) s w =
      d.progressiveRealExtension hT.le (fun t z => k' (t.val,X z t)) s w := by
    filter_upwards [hk] with w hw
    filter_upwards [hw,ae_restrict_mem (μ := volume) measurableSet_Ioc] with s hks hs
    simp only [progressiveRealExtension]
    rwa [scalarTimeClamp_value d.T hT.le s (Ioc_subset_Icc_self hs)]
  refine ⟨hJ.congr_integrand_occupation_ae hℱ hk'm hkExt,?_,?_⟩
  · filter_upwards [hEq,hk] with w hw hk t
    rw [hw t]
    congr 1
    unfold planarPathCoefficientIntegral
    apply congrArg (((X w) ⟨0,le_rfl,hT.le⟩).1 + ·)
    apply integral_congr_ae
    refine (ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right t.2.2) hk).mono ?_
    intro s h
    change -(k (s,X w (scalarTimeClamp d.T hT.le s)))^2 / 2 =
      -(k' (s,X w (scalarTimeClamp d.T hT.le s)))^2 / 2
    rw [h]
  · filter_upwards [hCal,hMarg,he] with s hs hμ hMN
    have hh : (fun w => M (s,Y s w)) =ᵐ[μ] fun w => N (s,Y s w) :=
      ae_of_ae_map ((hY.comp (measurable_const.prodMk measurable_id)).aemeasurable) (hμ.ae_eq hMN)
    exact ⟨hs.1,EventuallyEq.trans hh.symm hs.2⟩

/-- The selected conditional mean survives a deterministic restart with
the same time sections and the same underlying path law. -/
theorem conditional_price_calibration_restart
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (δ : ℝ) (hδ : 0 ≤ δ) (hδT : δ < d.T)
    (X : Ω → VectorPath d.T) (M : ℝ × ℝ → ℝ) (v : ℝ × (ℝ × ℝ) → ℝ)
    (hCal : HasConditionalPriceCalibration hT.le μ X M v) :
    HasConditionalPriceCalibration (sub_nonneg.mpr hδT.le) μ (restartPlanarPath hδ ∘ X)
      (scalarTimeShiftCoefficient M δ) (fun z => v (δ+z.1,z.2)) := by
  have hp := restart_time_measurePreserving d.T δ
  have hCal' := hp.quasiMeasurePreserving.ae
    (ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc hδ le_rfl) hCal)
  filter_upwards [hCal',ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht ht'
  dsimp only [Function.comp_apply, ContinuousMap.coe_mk, restartPlanarPath, scalarTimeShiftCoefficient]
  rw [scalarTimeClamp_restart hδ hδT.le (Ioc_subset_Icc_self ht')]
  exact ht

end LSV.OriginalLSVCoefficientValues

namespace LSV

/-- The local variance bounds in (15.5) restrict to a restarted interval. -/
theorem TriangularLocalVarianceCoefficients.restart {T δ : ℝ} {I : Set ℝ}
    {a : ℝ × ℝ → ℝ} {v : ℝ × (ℝ × ℝ) → ℝ}
    (h : TriangularLocalVarianceCoefficients T I a v) (hδ : 0 ≤ δ) :
    TriangularLocalVarianceCoefficients (T-δ) I (scalarTimeShiftCoefficient a δ)
      (fun z => v (δ+z.1,z.2)) := by
  intro R hR
  obtain ⟨a₀,a₁,v₀,v₁,La,Lv,ha,hv,hLa,hLv,hbound⟩ := h R hR
  refine ⟨a₀,a₁,v₀,v₁,La,Lv,ha,hv,hLa,hLv,?_⟩
  intro t ht
  exact hbound (δ+t) ⟨add_nonneg hδ ht.1,by linarith [ht.2]⟩

/-- The time-dependent correlation modulus in (15.5) stays integrable on
the restarted interval, using its original translate. -/
theorem TriangularLocalCorrelationModulus.restart {T δ : ℝ} {I : Set ℝ}
    {ρ : ℝ × (ℝ × ℝ) → ℝ}
    (h : TriangularLocalCorrelationModulus T I ρ) (hδ : 0 ≤ δ) :
    TriangularLocalCorrelationModulus (T-δ) I (fun z => ρ (δ+z.1,z.2)) := by
  intro R hR
  obtain ⟨j,hj,hbound⟩ := h R hR
  have hp := restart_time_measurePreserving T δ
  have hs : Ioc δ T ⊆ Ioc 0 T := Ioc_subset_Ioc hδ le_rfl
  exact ⟨fun s => j (δ+s),hp.integrable_comp_of_integrable (hj.mono_measure (Measure.restrict_mono hs le_rfl)),
    hp.quasiMeasurePreserving.ae (ae_restrict_of_ae_restrict_of_subset hs hbound)⟩

end LSV
