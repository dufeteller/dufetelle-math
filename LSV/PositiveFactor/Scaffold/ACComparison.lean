/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Heston.CIR.MomentEvolution
import LSV.Classical.WholeSpaceCoefficientOccupation

/-! Generic fixed-index tools for the positive-factor branch. Adapted from the
existing Heston proofs; no modifications to their declarations. -/
open MeasureTheory ProbabilityTheory Set Filter Polynomial
open scoped Topology ContDiff Polynomial BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace LSV.PositiveFactor.Scaffold
noncomputable section
open LSV.Heston LSV.HestonPreparation

/-- A bounded AC subsolution test yields a comparison of the actual G0 laws.
The generator integrability is derived from the fluxes, not postulated. -/
theorem curve_AC_subsolution
    {d : OriginalLSVCoefficientValues} {hT : 0 < d.T} {lam : ℝ} {hlam : 0 ≤ lam}
    {μ : ProbabilityMeasure (ℝ × ℝ)}
    (C : d.WholeSpaceDensityCurve hT lam hlam μ)
    (H : OriginalLSVCoefficientValues.WholeSpaceGeneratorFluxes C)
    (R : ℝ) (hR : R ∈ Icc 0 d.T) (Φ : SpatialACFluxTest R)
    (hres : ∀ s ∈ Icc 0 R, ∀ z : ℝ × ℝ,
      Φ.rate (s,z) + d.wholeSpaceGenerator C.density (fun w => Φ.test (s,w)) (s,z) ≤ 0) :
    (∫ z, Φ.test (R,z) ∂(C.law R : Measure (ℝ × ℝ))) ≤
      ∫ z, Φ.test (0,z) ∂(μ : Measure (ℝ × ℝ)) := by
  let Tm := volume.restrict (Ioc 0 R)
  let rate := fun s : ℝ => ∫ z, Φ.rate (s,z) ∂(C.law s : Measure (ℝ × ℝ))
  let source := Φ.generatorSource (d.wholeSpaceGeneratorFluxVector C.density)
  have htime : Tm ≤ compactTimeMeasure d.T := by
    apply Measure.restrict_mono _ le_rfl
    intro s hs
    exact ⟨hs.1.le, hs.2.trans hR.2⟩
  have hΦm : Measurable Φ.rate := Φ.rate_jet_measurable 0
  have hRateM : Measurable rate :=
    (hΦm.stronglyMeasurable.integral_kernel_prod_right'
      (κ := narrowContinuousKernel C.law C.continuous)).measurable
  have hRateBound (s : ℝ) (hs : s ∈ Icc 0 R) (z : ℝ × ℝ) :
      ‖Φ.rate (s,z)‖ ≤ Φ.bound := by
    rw [Real.norm_eq_abs]
    exact Φ.rate_bound s hs 0 z
  have hRateInt : Integrable rate Tm := by
    refine (integrable_const Φ.bound).mono' hRateM.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with s hs
    have hnorm := norm_integral_le_of_norm_le_const
      (μ := (C.law s : Measure (ℝ × ℝ)))
      (ae_of_all _ (hRateBound s ⟨hs.1.le, hs.2⟩))
    simpa [rate] using hnorm
  have hSourceInt : Integrable source Tm := by
    apply Φ.generatorSource_integrable
    intro i
    exact ((C.centered_generatorFluxes_tendsto H i).1).mono_measure
      (Measure.prod_mono htime le_rfl)
  have hRateIntAt (s : ℝ) (hs : s ∈ Icc 0 R) :
      Integrable (fun z => Φ.rate (s,z)) (C.law s : Measure (ℝ × ℝ)) :=
    (integrable_const Φ.bound).mono'
      (hΦm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (ae_of_all _ (hRateBound s hs))
  have hFi (i : Fin 4) : Integrable (d.wholeSpaceGeneratorFluxVector C.density i)
      (Tm.prod (volume : Measure (ℝ × ℝ))) :=
    ((C.centered_generatorFluxes_tendsto H i).1).mono_measure (Measure.prod_mono htime le_rfl)
  have hSlices : ∀ᵐ s ∂Tm, ∀ i : Fin 4,
      Integrable (fun z => d.wholeSpaceGeneratorFluxVector C.density i (s,z)) volume :=
    Filter.eventually_all.mpr (fun i => (hFi i).prod_right_ae)
  have hSum : (fun s => rate s + source s) ≤ᵐ[Tm] 0 := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc,
      (C.density_slices).filter_mono (ae_mono htime), hSlices] with s hs hrep hslice
    have hsR : s ∈ Icc 0 R := ⟨hs.1.le, hs.2⟩
    have hsT : s ∈ Icc 0 d.T := ⟨hs.1.le, hs.2.trans hR.2⟩
    let L := fun z => d.wholeSpaceGenerator C.density (fun w => Φ.test (s,w)) (s,z)
    have hp : Measurable (fun z => C.density (s,z)) :=
      C.measurable.comp (measurable_const.prodMk measurable_id)
    have hPair (i : Fin 4) : Integrable (fun z => Φ.generatorTest i (s,z) *
        d.wholeSpaceGeneratorFluxVector C.density i (s,z)) volume := by
      have hm : Measurable (fun z : ℝ × ℝ => Φ.generatorTest i (s,z)) :=
        (Φ.generatorTest_measurable i).comp (measurable_const.prodMk measurable_id)
      exact (hslice i).bdd_mul hm.aestronglyMeasurable (ae_of_all _ (fun z => by
        simpa only [Real.norm_eq_abs] using Φ.generatorTest_bound i s hsR z))
    have hPairSum : Integrable (fun z => ∑ i : Fin 4, Φ.generatorTest i (s,z) *
        d.wholeSpaceGeneratorFluxVector C.density i (s,z)) volume :=
      integrable_finsetSum Finset.univ (fun i _ => hPair i)
    have hEq (z : ℝ × ℝ) :
        (∑ i : Fin 4, Φ.generatorTest i (s,z) *
          d.wholeSpaceGeneratorFluxVector C.density i (s,z)) = C.density (s,z) * L z := by
      change spatialFluxGeneratorPairing (d.wholeSpaceGeneratorFluxVector C.density)
        (fun w => Φ.test (s,w)) (s,z) = _
      rw [← d.wholeSpaceWeakGeneratorKernel_one]
      exact C.generatorKernel_eq_density H _ (s,z) hsT
    have hLi : Integrable L (C.law s : Measure (ℝ × ℝ)) := by
      rw [hrep, integrable_withDensity_iff hp.ennreal_ofReal
        (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
      apply hPairSum.congr
      exact ae_of_all _ (fun z => by
        change (∑ i : Fin 4, Φ.generatorTest i (s,z) *
          d.wholeSpaceGeneratorFluxVector C.density i (s,z)) =
          L z * (ENNReal.ofReal (C.density (s,z))).toReal
        rw [hEq, ENNReal.toReal_ofReal (C.nonnegative (s,z)), mul_comm])
    have hGen : source s = ∫ z, L z ∂(C.law s : Measure (ℝ × ℝ)) := by
      rw [hrep, integral_withDensity_ofReal volume (fun z => C.density (s,z))
        hp.aemeasurable (ae_of_all _ (fun z => C.nonnegative (s,z)))]
      exact integral_congr_ae (ae_of_all _ (fun z => by
        change (∑ i : Fin 4, Φ.generatorTest i (s,z) *
          d.wholeSpaceGeneratorFluxVector C.density i (s,z)) = _
        rw [hEq]))
    change rate s + source s ≤ 0
    rw [hGen]
    dsimp only [rate]
    rw [← integral_add (hRateIntAt s hsR) hLi]
    exact integral_nonpos (fun z => hres s hsR z)
  have hI : (∫ s, rate s ∂Tm) + (∫ s, source s ∂Tm) ≤ 0 := by
    rw [← integral_add hRateInt hSourceInt]
    exact integral_nonpos_of_ae hSum
  have he := C.law_equation_AC_within H R hR Φ
  simp only [intervalIntegral.integral_of_le hR.1] at he
  change (∫ z, Φ.test (R,z) ∂(C.law R : Measure (ℝ × ℝ))) =
      (∫ z, Φ.test (0,z) ∂(μ : Measure (ℝ × ℝ))) +
      (∫ s, rate s ∂Tm) + (∫ s, source s ∂Tm) at he
  linarith only [he, hI]

end
end LSV.PositiveFactor.Scaffold
