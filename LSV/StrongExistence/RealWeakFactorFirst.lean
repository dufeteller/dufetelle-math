import LSV.StrongExistence.SpecifiedPositiveRealization

/-! The selected real-factor weak law supplies the same canonical
interface as the positive profile. -/

open MeasureTheory ProbabilityTheory Set Filter
set_option autoImplicit false
set_option maxHeartbeats 3200000

namespace LSV.OriginalLSVCoefficientValues.WholeSpaceDensityCurve

variable {d : OriginalLSVCoefficientValues} {hT : 0 < d.T} {lam : ℝ} {hlam : 0 ≤ lam}
  {μ₀ : ProbabilityMeasure (ℝ × ℝ)} {C : d.WholeSpaceDensityCurve hT lam hlam μ₀}
  {H : WholeSpaceGeneratorFluxes C}

/-- The real-factor equations in factor-first coordinates. -/
noncomputable def factorFirstCoefficients (C : d.WholeSpaceDensityCurve hT lam hlam μ₀)
    (H : WholeSpaceGeneratorFluxes C) : FactorFirstCoefficients :=
  let p := fun w : ℝ × (ℝ × ℝ) => Real.exp w.2.1 * Real.sqrt (d.wholeSpaceEffectiveVariance C.density w)
  let hp := measurable_snd.fst.exp.mul (C.effectiveVariance_measurable H).sqrt
  {
    priceB := fun w => p w * d.rho w
    priceU := fun w => p w * Real.sqrt (1 - (d.rho w)^2)
    factorDrift := d.b
    factorDiffusion := d.eta
    priceB_measurable := hp.mul d.rho_measurable
    priceU_measurable := hp.mul (measurable_const.sub (d.rho_measurable.pow_const 2)).sqrt
    factorDrift_measurable := d.b_measurable
    factorDiffusion_measurable := d.eta_measurable
  }

/-- Use the same selected real-factor paths and Brownian factor driver.
The construction of the orthogonal Brownian noise keeps the law fixed. -/
theorem OriginalSDEPathLaw.exists_specified_factor_first (S : C.OriginalSDEPathLaw H) :
    ∃ Q : d.SpecifiedCanonicalFactorFirstWeakLaw hT.le (C.factorFirstCoefficients H),
      Q.pathLaw = S.covarianceLaw.pathLaw := by
  obtain ⟨U,J,K,hUm,hU,hX,_,hJ,hK,hEq⟩ := S.exists_exponential_factor_first_sde
  let noise : VectorPath d.T → VectorPath d.T := fun u =>
    ⟨fun t => (S.B u t,U u t), (S.B u).continuous.prodMk (U u).continuous⟩
  let ℱ := relativeCompletedFiltration S.covarianceLaw.pathLaw (planarNaturalPathFiltration d.T)
  have hBm : Measurable S.B := ContinuousMap.measurable_iff_eval.2
    (fun t => ((S.factorBrownian.stronglyAdapted t).mono (ℱ.le t)).measurable)
  refine ⟨⟨S.covarianceLaw.pathLaw,noise,ContinuousMap.measurable_iff_eval.2 (fun t => ?_),S.factorBrownian,
    hU,(fun s t hst => (hX s t hst).1),(fun s t hst => (hX s t hst).2),?_⟩,rfl⟩
  · exact ((ContinuousMap.measurable_eval t).comp hBm).prodMk ((ContinuousMap.measurable_eval t).comp hUm)
  · exact ⟨J,K,S.factorIntegral,hJ,hK,S.factorIto,hEq⟩

end LSV.OriginalLSVCoefficientValues.WholeSpaceDensityCurve
