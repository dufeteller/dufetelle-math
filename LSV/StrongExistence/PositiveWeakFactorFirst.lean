/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.PositiveFactor.Model.WeakSolution
import LSV.StrongExistence.SpecifiedPositiveRealization
import LSV.StrongExistence.CalibratedLogPriceIto

/-! The selected positive-factor weak law supplies the factor-first
canonical law required for the general realization theorem. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ContDiff
set_option autoImplicit false
set_option maxHeartbeats 3200000

namespace LSV.PositiveFactor

open Scaffold LSV.Heston LSV.HestonPreparation

variable {A : LocalVariance} {P : PositiveParameters} {F : PositiveInput A P}
  {μ : ProbabilityMeasure (ℝ × ℝ)} {I : PositiveInitialData P μ}

/-- The two genuine price integrals use the original weak price noise
and the actual normalized quotient on the same canonical paths. -/
theorem PositiveFactorWeakSolution.exponential_price_ito
    (S : PositiveFactorWeakSolution A P F μ I) :
    let d := F.coefficients 0
    ∃ E : PositivePath A.T → PositiveScalarPath A.T,
      d.IsContinuousLocalUnitClockItoIntegral A.T_pos.le S.common.physicalLaw.toMeasure
        (completedNatural A.T S.common.physicalLaw) (fun t u => S.W u t)
        (d.progressiveRealExtension A.T_pos.le (fun t u =>
          Real.exp (u t).1 * Real.sqrt (F.priceField μ I S.common (t.val, u t)))) E ∧
      ∀ u t, E u t = Real.exp (u t).1 - Real.exp (u ⟨0, le_rfl, A.T_pos.le⟩).1 := by
  intro d
  let : Fact (0 ≤ d.T) := ⟨A.T_pos.le⟩
  let c := F.targetField μ I S.common
  have he : ∀ᵐ u ∂S.common.physicalLaw.toMeasure, ∀ t,
      S.U u t = c.pathCompensated A.T A.T_pos.le 0 t u := by
    filter_upwards [S.original_coefficients,S.original_equations] with u hu hEq t
    let Z := fun r => u (scalarTimeClamp A.T A.T_pos.le r)
    let a := fun r => A.a (r,(Z r).1) * F.v (r,(Z r).2) / F.originalMoment μ I S.common (r,(Z r).1)
    have hD : planarPathCoefficientIntegral (c.drift 0) A.T A.T_pos.le t u =
        -(∫ r in Ioc 0 t.val, a r) / 2 := by
      unfold planarPathCoefficientIntegral
      rw [← integral_neg, ← integral_div]
      apply setIntegral_congr_fun measurableSet_Ioc
      intro r hr
      have h := (hu (scalarTimeClamp A.T A.T_pos.le r)).2.1
      rw [scalarTimeClamp_value A.T A.T_pos.le r ⟨hr.1.le,hr.2.trans t.2.2⟩] at h
      exact congrArg (fun v : ℝ => -v/2) h
    change S.U u t = (u t).1 - (u ⟨0,le_rfl,A.T_pos.le⟩).1 -
      planarPathCoefficientIntegral (c.drift 0) A.T A.T_pos.le t u
    rw [hD]
    linarith only [(hEq t).2.1]
  exact d.exponential_price_ito (hT := A.T_pos) c S.common.physicalLaw (fun _ => rfl)
    (compact_generator_integrable c _ S.drift_integrable S.covariance_integrable) S.compact_problem
    (coefficient_timeLaw_integrable A.T A.T_pos.le S.common.physicalLaw (c.drift 0)
      (c.drift_measurable 0) (S.drift_integrable 0))
    (covProcess_path_integrable d A.T_pos c S.common.physicalLaw S.covariance_integrable 0)
    (fun w _ => positive_price_variance_pos d _ (positive_model_moment_pos d S.common.density) w)
    (fun t u => S.U u t) S.priceIto.stronglyAdapted (fun u => (S.U u).continuous) he
    S.W S.U S.priceBrownian S.priceIto he

/-- Completed factor-first coefficients of the actual weak solution.
On the physical domain they equal the literal equations in the book. -/
noncomputable def PositiveFactorWeakSolution.factorFirstCoefficients
    (S : PositiveFactorWeakSolution A P F μ I) : FactorFirstCoefficients :=
  let c := F.targetField μ I S.common
  let k := fun w => Real.exp w.2.1 * Real.sqrt (c.covariance 0 w)
  let hk := measurable_snd.fst.exp.mul (c.covariance_measurable 0).sqrt
  let ρ := F.correlationField
  let hr := positive_completed_correlation_measurable (F.coefficients 0)
  {
    priceB := fun w => k w * ρ w
    priceU := fun w => k w * Real.sqrt (1 - (ρ w)^2)
    factorDrift := fun w => F.driftField (w.1,(0,w.2))
    factorDiffusion := fun w => Real.sqrt (F.factorField (w.1,(0,w.2)))
    priceB_measurable := hk.mul hr
    priceU_measurable := hk.mul (measurable_const.sub (hr.pow_const 2)).sqrt
    factorDrift_measurable := (c.drift_measurable 1).comp
      (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
    factorDiffusion_measurable := (c.covariance_measurable 2).sqrt.comp
      (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
  }

/-- Rotate the weak price noise on the selected physical path space.
The actual law, factor driver, and both stochastic equations are retained. -/
theorem PositiveFactorWeakSolution.exists_specified_factor_first_log
    (S : PositiveFactorWeakSolution A P F μ I) :
    let d := F.coefficients 0
    ∃ H : d.SpecifiedCanonicalFactorFirstWeakLaw A.T_pos.le S.factorFirstCoefficients,
      H.pathLaw = S.common.physicalLaw ∧
        d.HasCalibratedFactorFirstLogEquations A.T_pos.le (F.originalMoment μ I S.common)
          F.mu (fun w => F.s w * Real.sqrt w.2) (fun w => F.v (w.1,w.2.2)) F.rho H.pathLaw
          (relativeCompletedFiltration H.pathLaw.toMeasure (planarNaturalPathFiltration d.T))
          id (fun t w => (H.noise w t).1) (fun t w => (H.noise w t).2) := by
  intro d
  let : Fact (0 ≤ d.T) := ⟨A.T_pos.le⟩
  let m := S.common.physicalLaw.toMeasure
  let ℱ := completedNatural A.T S.common.physicalLaw
  let c := F.targetField μ I S.common
  let r := fun (t : Icc (0 : ℝ) A.T) (u : PositivePath A.T) => F.correlationField (t.val,u t)
  let k := fun (t : Icc (0 : ℝ) A.T) (u : PositivePath A.T) =>
    Real.exp (u t).1 * Real.sqrt (c.covariance 0 (t.val,u t))
  have hc : relativeCompletedFiltration m ℱ = ℱ := relativeCompletedFiltration_idempotent m _
  have hp (f : PositiveSpaceTime → ℝ) (hf : Measurable f) :
      IsStronglyProgressive ℱ (fun t (u : PositivePath A.T) => f (t.val,u t)) := by
    intro t
    exact (planarPathCoefficient_progressive A.T f hf t).mono
      (sup_le_sup le_rfl (MeasurableSpace.comap_mono (le_relativeCompletedFiltration m _ t)))
  have hk : IsStronglyProgressive ℱ k :=
    hp _ (measurable_snd.fst.exp.mul (c.covariance_measurable 0).sqrt)
  have hr : IsStronglyProgressive ℱ r := hp _ (positive_completed_correlation_measurable d)
  have hb (t : Icc (0 : ℝ) A.T) (u : PositivePath A.T) : |r t u| ≤ d.rhoStar :=
    positive_completed_correlation_bound d (t.val,u t)
  obtain ⟨L,N,hLm,hNm,-,-,hU,hBU,hWU,hX⟩ :=
    d.exists_factor_first_rotation A.T_pos m ℱ (fun t u => S.W u t) (fun t u => S.B u t)
      r S.priceBrownian S.factorBrownian (fun u => (S.W u).continuous) (fun u => (S.B u).continuous)
      hr d.rhoStar d.rhoStar_nonneg d.rhoStar_lt_one hb S.correlation hc
  let U := fun u => L u + N u
  obtain ⟨E,hEI,hE⟩ := S.exponential_price_ito
  obtain ⟨J,K,hJ,hK,he⟩ := d.exists_factor_first_price_integrals A.T_pos m ℱ hc
    (fun t u => S.W u t) (fun t u => S.B u t) (fun t u => U u t) k r
    S.priceBrownian S.factorBrownian hU (fun u => (S.W u).continuous)
    (fun u => (S.B u).continuous) (fun u => (U u).continuous) hk hr
    (fun t u => (hb t u).trans d.rhoStar_lt_one.le) S.correlation hWU hBU E hEI
  let kLog := fun (t : Icc (0 : ℝ) A.T) (u : PositivePath A.T) =>
    Real.sqrt (c.covariance 0 (t.val,u t))
  obtain ⟨Jlog,Klog,hJlog,hKlog,hLog⟩ := d.exists_factor_first_price_integrals A.T_pos m ℱ hc
    (fun t u => S.W u t) (fun t u => S.B u t) (fun t u => U u t) kLog r
    S.priceBrownian S.factorBrownian hU (fun u => (S.W u).continuous)
    (fun u => (S.B u).continuous) (fun u => (U u).continuous)
    (hp _ (c.covariance_measurable 0).sqrt) hr
    (fun t u => (hb t u).trans d.rhoStar_lt_one.le) S.correlation hWU hBU S.U S.priceIto
  let noise : PositivePath A.T → PositivePath A.T := fun u =>
    ⟨fun t => (S.B u t, U u t), (S.B u).continuous.prodMk (U u).continuous⟩
  have hBm : Measurable S.B := ContinuousMap.measurable_iff_eval.2
    (fun t => ((S.factorBrownian.stronglyAdapted t).mono (ℱ.le t)).measurable)
  have hUm : Measurable U := hLm.add hNm
  refine ⟨⟨S.common.physicalLaw,noise,ContinuousMap.measurable_iff_eval.2 (fun t => ?_),S.factorBrownian,
    hU,(fun s t hst => (hX s t hst).1),(fun s t hst => (hX s t hst).2),?_⟩,rfl,?_⟩
  · exact ((ContinuousMap.measurable_eval t).comp hBm).prodMk ((ContinuousMap.measurable_eval t).comp hUm)
  · refine ⟨J,K,S.V,hJ,hK,S.factorIto,?_⟩
    filter_upwards [he,S.original_equations,S.original_coefficients] with u hu hf hC t
    refine ⟨?_,?_⟩
    · change Real.exp (u t).1 = Real.exp (u ⟨0,le_rfl,A.T_pos.le⟩).1 + J u t + K u t
      calc
        _ = Real.exp (u ⟨0,le_rfl,A.T_pos.le⟩).1 + E u t :=
          sub_eq_iff_eq_add'.mp (hE u t).symm
        _ = Real.exp (u ⟨0,le_rfl,A.T_pos.le⟩).1 + (J u t + K u t) :=
          congrArg (fun z : ℝ => Real.exp (u ⟨0,le_rfl,A.T_pos.le⟩).1 + z) (hu t)
        _ = _ := (add_assoc _ _ _).symm
    · have hD : planarPathCoefficientIntegral
          (fun w => S.factorFirstCoefficients.factorDrift (w.1,w.2.2)) A.T A.T_pos.le t u =
            ∫ s in Ioc 0 t.val, F.mu (s,(u (scalarTimeClamp A.T A.T_pos.le s)).2) := by
        apply setIntegral_congr_fun measurableSet_Ioc
        intro s hs
        let v := scalarTimeClamp A.T A.T_pos.le s
        have hh := (hC v).2.2.2.1
        rw [scalarTimeClamp_value A.T A.T_pos.le s ⟨hs.1.le,hs.2.trans t.2.2⟩] at hh
        exact hh
      change (u t).2 = (u ⟨0,le_rfl,A.T_pos.le⟩).2 +
        planarPathCoefficientIntegral (fun w => S.factorFirstCoefficients.factorDrift (w.1,w.2.2))
          A.T A.T_pos.le t u + S.V u t
      rw [hD]
      exact (hf t).2.2.1

  · let M := F.originalMoment μ I S.common
    let v := fun w : PositiveSpaceTime => F.v (w.1,w.2.2)
    let k₀ := calibratedLogPriceVolatility d.a M v
    let b₀ := calibratedLogPriceDrift d.a M v
    have hv : Measurable v := F.v_measurable.comp (measurable_fst.prodMk measurable_snd.snd)
    have hVol (t : Icc (0 : ℝ) A.T) (z : ℝ × ℝ) (hz : 0 < z.2) :
        k₀ (t.val,z) = Real.sqrt (A.a (t.val,z.1)*F.v (t.val,z.2)/M (t.val,z.1)) :=
      calibratedLogPriceVolatility_formula d.a M v _ (A.amin_pos.le.trans (A.bounds _ t.2 _).1)
        (F.v_pos _ t.2 _ hz).le
    have hVolPath : ∀ᵐ u ∂m, ∀ t, kLog t u = k₀ (t.val,u t) := by
      filter_upwards [S.original_coefficients] with u hu t
      exact (congrArg Real.sqrt (hu t).2.1).trans (hVol t (u t) (hu t).1).symm
    have hDrift (t : ℝ) (ht : t ∈ Icc 0 A.T) (z : ℝ × ℝ) (hz : 0 < z.2) :
        b₀ (t,z) = -(A.a (t,z.1)*F.v (t,z.2)/M (t,z.1))/2 :=
      calibratedLogPriceDrift_formula d.a M v _ (A.amin_pos.le.trans (A.bounds t ht _).1)
        (S.moment_positive _).le (F.v_pos _ ht _ hz).le
    have hProg := calibratedLogPriceVolatility_measurable d.a M v d.a_measurable S.moment_measurable hv
    have hR : Measurable F.correlationField := positive_completed_correlation_measurable d
    have hKB : Measurable (fun z => k₀ z * F.correlationField z) := hProg.mul hR
    have hKU : Measurable (fun z => k₀ z * Real.sqrt (1 - (F.correlationField z)^2)) :=
      hProg.mul ((measurable_const.sub (hR.pow_const 2)).sqrt)
    have hJ' := hJlog.congr_integrand_path_ae hc
      (d.progressiveRealExtension_measurable A.T_pos.le ℱ _
        (hp _ hKB))
      (hVolPath.mono (fun _ hw => ae_of_all _ (fun s => by
        simp only [OriginalLSVCoefficientValues.progressiveRealExtension, r,
          hw (scalarTimeClamp d.T A.T_pos.le s)])))
    have hK' := hKlog.congr_integrand_path_ae hc
      (d.progressiveRealExtension_measurable A.T_pos.le ℱ _
        (hp _ hKU))
      (hVolPath.mono (fun _ hw => ae_of_all _ (fun s => by
        simp only [OriginalLSVCoefficientValues.progressiveRealExtension, r,
          hw (scalarTimeClamp d.T A.T_pos.le s)])))
    have hI := covProcess_path_integrable d A.T_pos c S.common.physicalLaw S.covariance_integrable 0
    have hbI : ∀ᵐ u ∂m, IntegrableOn
        (fun s => b₀ (s,u (scalarTimeClamp A.T A.T_pos.le s))) (Ioc 0 A.T) := by
      filter_upwards [hI,S.original_coefficients] with u hi hu
      exact (hi.neg.div_const 2).congr (by
        filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with s hs
        let t := scalarTimeClamp A.T A.T_pos.le s
        have ht : s ∈ Icc 0 A.T := Ioc_subset_Icc_self hs
        have h := (hu t).2.1
        rw [scalarTimeClamp_value A.T A.T_pos.le s ht] at h
        change -(c.covariance 0 ((scalarTimeClamp d.T A.T_pos.le s).val,
          u (scalarTimeClamp d.T A.T_pos.le s)))/2 = b₀ (s,u t)
        have hs' : s ∈ Icc 0 d.T := ht
        rw [scalarTimeClamp_value d.T A.T_pos.le s hs']
        change -(F.priceField μ I S.common (s,u t))/2 = b₀ (s,u t)
        rw [h,hDrift _ ht _ (hu t).1])
    have hdI := (coefficient_timeLaw_integrable A.T A.T_pos.le S.common.physicalLaw
      (c.drift 1) (c.drift_measurable 1) (S.drift_integrable 1)).prod_left_ae
    have hFactorI : d.HasIntegrableFactorDrift A.T_pos.le F.mu m id := by
      filter_upwards [hdI,S.original_coefficients] with u hi hu
      exact hi.congr (by
        filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with s hs
        let t := scalarTimeClamp A.T A.T_pos.le s
        have h := (hu t).2.2.2.1
        rw [scalarTimeClamp_value A.T A.T_pos.le s (Ioc_subset_Icc_self hs)] at h
        exact h)
    have hLogEq : d.HasCalibratedFactorFirstLogEquations A.T_pos.le M F.mu
        (fun w => F.s w * Real.sqrt w.2) v F.correlationField m ℱ id
        (fun t u => S.B u t) (fun t u => U u t) := by
      refine ⟨⟨Jlog,Klog,hJ',hK',hbI,?_⟩,hFactorI,S.V,S.factorIto_original,?_⟩
      · filter_upwards [S.original_equations,S.positive_paths,hLog] with u hu hy hlog t
        have hD : planarPathCoefficientIntegral b₀ A.T A.T_pos.le t.val u =
            -(∫ s in Ioc 0 t.val, A.a (s,(u (scalarTimeClamp A.T A.T_pos.le s)).1)*
              F.v (s,(u (scalarTimeClamp A.T A.T_pos.le s)).2)/
              M (s,(u (scalarTimeClamp A.T A.T_pos.le s)).1))/2 := by
          unfold planarPathCoefficientIntegral
          rw [← integral_neg,← integral_div]
          apply setIntegral_congr_fun measurableSet_Ioc
          intro s hs
          exact hDrift s ⟨hs.1.le,hs.2.trans t.2.2⟩ _ (hy _)
        change (u t).1 = (u ⟨0,le_rfl,A.T_pos.le⟩).1 +
          planarPathCoefficientIntegral b₀ A.T A.T_pos.le t.val u + Jlog u t + Klog u t
        have hSum := hlog t
        change S.U u t = Jlog u t + Klog u t at hSum
        rw [hD,(hu t).2.1,hSum]
        change _ - (∫ s in Ioc 0 t.val, A.a (s,(u (scalarTimeClamp A.T A.T_pos.le s)).1)*
          F.v (s,(u (scalarTimeClamp A.T A.T_pos.le s)).2)/
          M (s,(u (scalarTimeClamp A.T A.T_pos.le s)).1))/2 + _ = _
        ring
      · exact S.original_equations.mono (fun _ hw t => (hw t).2.2.1)
    exact hLogEq.congr_correlation (hT := A.T_pos) hc S.stateAdapted S.moment_measurable hv
      F.rho_measurable (S.original_coefficients.mono (fun _ hw t => (hw t).2.2.2.2))

/-- The selected weak law in exponential-price coordinates. -/
theorem PositiveFactorWeakSolution.exists_specified_factor_first
    (S : PositiveFactorWeakSolution A P F μ I) :
    let d := F.coefficients 0
    ∃ H : d.SpecifiedCanonicalFactorFirstWeakLaw A.T_pos.le S.factorFirstCoefficients,
      H.pathLaw = S.common.physicalLaw := by
  obtain ⟨H,hH,_⟩ := S.exists_specified_factor_first_log
  exact ⟨H,hH⟩

end LSV.PositiveFactor
