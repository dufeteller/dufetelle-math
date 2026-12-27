/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.LinearOccupation
import LSV.SpatialCutoffGeneratorConvergence
import LSV.SpatialACFluxEquation

/-!
# Time dependent linear tests from the compact planar equation

We pass directly to the four fluxes in the bounded test identity.
This is the linear form of the extension in the classical construction.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal ContDiff
set_option autoImplicit false
namespace LSV.Interval.LinearCurve
noncomputable section

variable {T : ℝ} {hT : 0 < T} {μ₀ : ProbabilityMeasure (ℝ × ℝ)}
  (C : LinearCurve hT μ₀)

theorem generator_pairing (φ : ℝ × ℝ → ℝ) (w : ℝ × ℝ × ℝ) :
    C.density w * C.generator φ w = spatialFluxGeneratorPairing C.generatorFluxVector φ w := by
  simp [spatialFluxGeneratorPairing,Fin.sum_univ_succ,spatialGeneratorJet,
    generatorFluxVector,generatorCoefficientVector,generator]
  ring

theorem on_past {t : ℝ} (ht : t ∈ Icc 0 T) (φ : ℝ × ℝ → ℝ) :
    (∫ s in Ioc 0 t, ∫ z, C.generator φ (s,z) ∂(C.law s : Measure (ℝ × ℝ))) =
      ∫ s in Ioc 0 t, ∫ z, spatialFluxGeneratorPairing C.generatorFluxVector φ (s,z) := by
  have hh : volume.restrict (Ioc 0 t) ≤ compactTimeMeasure T :=
    Measure.restrict_mono (show Ioc (0:ℝ) t ⊆ Icc 0 T from fun _ hs => ⟨hs.1.le,hs.2.trans ht.2⟩) le_rfl
  apply integral_congr_ae
  filter_upwards [ae_mono hh C.density_slices] with s hs
  rw [hs,integral_withDensity_ofReal volume (fun z => C.density (s,z))
    (C.measurable.comp (measurable_const.prodMk measurable_id)).aemeasurable
    (ae_of_all _ fun z => C.nonnegative (s,z))]
  exact integral_congr_ae (ae_of_all _ fun z => C.generator_pairing φ (s,z))

theorem past_integrable (H : C.Equation) {t : ℝ} (ht : t ∈ Icc 0 T) (i : Fin 4) :
    Integrable (C.generatorFluxVector i) ((volume.restrict (Ioc 0 t)).prod volume) :=
  (C.generatorFluxVector_integrable H i).mono_measure (Measure.prod_mono
    (Measure.restrict_mono (show Ioc (0:ℝ) t ⊆ Icc 0 T from fun _ hs => ⟨hs.1.le,hs.2.trans ht.2⟩) le_rfl) le_rfl)

theorem bounded_evolution (H : C.Equation)
    (φ : ℝ × ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (B : ℝ) (hB : 0 ≤ B)
    (hb : ∀ i z, |spatialTestJet φ i z| ≤ B) (t : ℝ) (ht : t ∈ Icc 0 T) :
    (∫ z, φ z ∂(C.law t : Measure (ℝ × ℝ))) = (∫ z, φ z ∂(μ₀ : Measure (ℝ × ℝ))) +
      ∫ s in 0..t, ∫ z, spatialFluxGeneratorPairing C.generatorFluxVector φ (s,z) := by
  let ν := (volume.restrict (Ioc 0 t)).prod (volume : Measure (ℝ × ℝ))
  have hi := C.past_integrable H ht
  have h₀ := spatialCutoffTest_probability_pairing_tendsto μ₀ φ hφ.continuous B (hb 0)
  have h₁ := spatialCutoffTest_probability_pairing_tendsto (C.law t) φ hφ.continuous B (hb 0)
  have hg := spatialFluxGeneratorPairing_cutoff_tendsto ν _ hi φ hφ B hB hb
  obtain ⟨M,hM,hm⟩ := spatialCutoffTest_uniform_jet_bound φ hφ B hB hb
  rw [intervalIntegral.integral_of_le ht.1,← integral_prod _
    (spatialFluxGeneratorPairing_integrable ν _ hi φ hφ B hB hb)]
  apply tendsto_nhds_unique h₁
  apply (h₀.add hg).congr'
  refine Eventually.of_forall fun n => ?_
  have hψ := spatialCutoffTest_smooth n φ hφ
  have he := H.evolution _ hψ (spatialCutoffTest_compact n φ) t ht
  rw [C.on_past ht,← integral_prod _
    (spatialFluxGeneratorPairing_integrable ν _ hi _ hψ M hM (hm n))] at he
  exact he.symm

theorem law_equation_AC_within (H : C.Equation)
    (R : ℝ) (hR : R ∈ Icc 0 T) (Φ : SpatialACFluxTest R) :
    (∫ z, Φ.test (R,z) ∂(C.law R : Measure (ℝ × ℝ))) =
      (∫ z, Φ.test (0,z) ∂(μ₀ : Measure (ℝ × ℝ))) +
      (∫ s in 0..R, ∫ z, Φ.rate (s,z) ∂(C.law s : Measure (ℝ × ℝ))) +
      ∫ s in 0..R, Φ.generatorSource C.generatorFluxVector s := by
  have heq (φ : ℝ × ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (B : ℝ) (hB : 0 ≤ B)
      (hb : ∀ i z, |spatialTestJet φ i z| ≤ B) (t : ℝ) (ht : t ∈ Icc 0 R) :
      (∫ z, φ z ∂(C.law t : Measure (ℝ × ℝ))) =
        (∫ z, φ z ∂(C.law 0 : Measure (ℝ × ℝ))) +
        ∫ s in 0..t, ∫ z, spatialFluxGeneratorPairing C.generatorFluxVector φ (s,z) := by
    rw [C.initial]
    exact C.bounded_evolution H φ hφ B hB hb t ⟨ht.1,ht.2.trans hR.2⟩
  have hh := spatial_flux_AC_equation R hR.1 C.law C.continuous
    C.generatorFluxVector (C.generatorFluxVector_measurable H) (C.past_integrable H hR) heq Φ
  simpa only [C.initial] using hh

end
end LSV.Interval.LinearCurve
