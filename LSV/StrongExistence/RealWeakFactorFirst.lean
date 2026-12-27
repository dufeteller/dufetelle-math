/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.SpecifiedPositiveRealization
import LSV.StrongExistence.CalibratedLogPriceIto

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
theorem OriginalSDEPathLaw.exists_specified_factor_first_log (S : C.OriginalSDEPathLaw H) :
    ∃ Q : d.SpecifiedCanonicalFactorFirstWeakLaw hT.le (C.factorFirstCoefficients H),
      Q.pathLaw = S.covarianceLaw.pathLaw ∧
        d.HasCalibratedFactorFirstLogEquations hT.le (d.wholeSpaceConditionalMoment C.density)
          d.b d.eta (fun w => Real.exp (d.ell w)) d.rho Q.pathLaw
          (relativeCompletedFiltration Q.pathLaw (planarNaturalPathFiltration d.T))
          id (fun t w => (Q.noise w t).1) (fun t w => (Q.noise w t).2) := by
  obtain ⟨U,J,K,hUm,hU,hX,_,hJ,hK,hEq,Jlog,Klog,hJlog,hKlog,hLog⟩ :=
    S.exists_factor_first_price_equations
  let noise : VectorPath d.T → VectorPath d.T := fun u =>
    ⟨fun t => (S.B u t,U u t), (S.B u).continuous.prodMk (U u).continuous⟩
  let ℱ := relativeCompletedFiltration S.covarianceLaw.pathLaw (planarNaturalPathFiltration d.T)
  have hBm : Measurable S.B := ContinuousMap.measurable_iff_eval.2
    (fun t => ((S.factorBrownian.stronglyAdapted t).mono (ℱ.le t)).measurable)
  refine ⟨⟨S.covarianceLaw.pathLaw,noise,ContinuousMap.measurable_iff_eval.2 (fun t => ?_),S.factorBrownian,
    hU,(fun s t hst => (hX s t hst).1),(fun s t hst => (hX s t hst).2),
    ⟨J,K,S.factorIntegral,hJ,hK,S.factorIto,hEq⟩⟩,rfl,?_⟩
  · exact ((ContinuousMap.measurable_eval t).comp hBm).prodMk ((ContinuousMap.measurable_eval t).comp hUm)
  · let M := d.wholeSpaceConditionalMoment C.density
    let v := fun w => Real.exp (d.ell w)
    have hVol (t : Icc (0 : ℝ) d.T) (z : ℝ × ℝ) :
        calibratedLogPriceVolatility d.a M v (t.val,z) =
          Real.sqrt (d.wholeSpaceEffectiveVariance C.density (t.val,z)) :=
      calibratedLogPriceVolatility_formula d.a M v _ (d.amin_pos.le.trans (d.a_bounds _ t.2 _).1)
        (Real.exp_pos _).le
    have hDrift (t : ℝ) (ht : t ∈ Icc 0 d.T) (z : ℝ × ℝ) :
        calibratedLogPriceDrift d.a M v (t,z) = -d.wholeSpaceEffectiveVariance C.density (t,z)/2 :=
      calibratedLogPriceDrift_formula d.a M v _ (d.amin_pos.le.trans (d.a_bounds t ht _).1)
        (H.core.conditional_positive _).le (Real.exp_pos _).le
    refine ⟨⟨Jlog,Klog,?_,?_,?_,?_⟩,S.driftPathIntegrable.mono (fun _ hw => hw.2),
      S.factorIntegral,S.factorIto,S.equations.mono (fun _ hw t => (hw t).2)⟩
    · simpa only [originalCorrelationProcess,← hVol, M, v, id_eq, noise, ContinuousMap.coe_mk] using hJlog
    · simpa only [originalCorrelationProcess,← hVol, M, v, id_eq, noise, ContinuousMap.coe_mk] using hKlog
    · filter_upwards [S.driftPathIntegrable] with u hu
      exact (hu.1.neg.div_const 2).congr (by
        filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with s hs
        exact (hDrift s (Ioc_subset_Icc_self hs) _).symm)
    · filter_upwards [S.equations,hLog] with u hu hlog t
      have hI : planarPathCoefficientIntegral (calibratedLogPriceDrift d.a M v) d.T hT.le t.val u =
          -planarPathCoefficientIntegral (d.wholeSpaceEffectiveVariance C.density) d.T hT.le t.val u/2 := by
        unfold planarPathCoefficientIntegral
        rw [← integral_neg,← integral_div]
        apply setIntegral_congr_fun measurableSet_Ioc
        intro s hs
        exact hDrift s ⟨hs.1.le,hs.2.trans t.2.2⟩ _
      change (u t).1 = (u ⟨0,le_rfl,hT.le⟩).1 +
        planarPathCoefficientIntegral (calibratedLogPriceDrift d.a M v) d.T hT.le t.val u +
        Jlog u t + Klog u t
      rw [hI,(hu t).1,hlog t]
      ring

/-- The selected weak law in exponential-price coordinates. -/
theorem OriginalSDEPathLaw.exists_specified_factor_first (S : C.OriginalSDEPathLaw H) :
    ∃ Q : d.SpecifiedCanonicalFactorFirstWeakLaw hT.le (C.factorFirstCoefficients H),
      Q.pathLaw = S.covarianceLaw.pathLaw := by
  obtain ⟨Q,hQ,_⟩ := S.exists_specified_factor_first_log
  exact ⟨Q,hQ⟩

end LSV.OriginalLSVCoefficientValues.WholeSpaceDensityCurve
