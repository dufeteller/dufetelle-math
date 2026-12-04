import LSV.PositiveFactor.Model.WeakSolution
import LSV.StrongExistence.SpecifiedPositiveRealization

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
theorem PositiveFactorWeakSolution.exists_specified_factor_first
    (S : PositiveFactorWeakSolution A P F μ I) :
    let d := F.coefficients 0
    ∃ H : d.SpecifiedCanonicalFactorFirstWeakLaw A.T_pos.le S.factorFirstCoefficients,
      H.pathLaw = S.common.physicalLaw := by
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
  let noise : PositivePath A.T → PositivePath A.T := fun u =>
    ⟨fun t => (S.B u t, U u t), (S.B u).continuous.prodMk (U u).continuous⟩
  have hBm : Measurable S.B := ContinuousMap.measurable_iff_eval.2
    (fun t => ((S.factorBrownian.stronglyAdapted t).mono (ℱ.le t)).measurable)
  have hUm : Measurable U := hLm.add hNm
  refine ⟨⟨S.common.physicalLaw,noise,ContinuousMap.measurable_iff_eval.2 (fun t => ?_),S.factorBrownian,
    hU,(fun s t hst => (hX s t hst).1),(fun s t hst => (hX s t hst).2),?_⟩,rfl⟩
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

end LSV.PositiveFactor
