/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.MeasureTheory.VectorMeasure.WithDensityVec
import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure
import LSV.Calibration.Comparison.V5Flux
import LSV.Calibration.Comparison.InitialTrace

/-!
# Variation of the signed measures in the comparison estimates

The norm throughout is the mass of the variation measure, with no factor
of one half. Integrability is explicit since Mathlib's vector density is
defined for arbitrary functions.
-/

open MeasureTheory Set Real Filter
open scoped ENNReal
set_option autoImplicit false
namespace LSV.Calibration.Comparison
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {V R f g b η : Ω → ℝ} {M N h β : ℝ}

/-- Identify the density discrepancy with the variation of the signed difference. -/
theorem variation_eq_distance (hf : Integrable f μ) (hg : Integrable g μ) :
    (SignedMeasure.totalVariation (μ.withDensityᵥ f - μ.withDensityᵥ g)).real univ = distance μ f g := by
  rw [← withDensityᵥ_sub' hf hg, SignedMeasure.totalVariation_eq_variation,
    Measure.variation_withDensityᵥ (f := fun x => f x - g x) (hf.sub hg), Measure.real,
    withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  simpa only [Real.norm_eq_abs, Pi.sub_apply, distance] using
    (integral_norm_eq_lintegral_enorm (hf.sub hg).aestronglyMeasurable).symm

/-- Two normalizations, computed against different conditional laws. -/
theorem normalized_variance_stability_tv (H : Bounds V R b η h β)
    (F : Fibre μ V R f M) (G : Fibre μ V R g N) :
    (SignedMeasure.totalVariation (μ.withDensityᵥ (fun y => V y/M*f y) -
      μ.withDensityᵥ (fun y => V y/N*g y))).real univ ≤
      2 * interpolate (1-1/β) (budget μ R f g)
        ((SignedMeasure.totalVariation (μ.withDensityᵥ f - μ.withDensityᵥ g)).real univ) := by
  rw [variation_eq_distance F.norm_mass.1 G.norm_mass.1,
    variation_eq_distance F.integrable G.integrable]
  exact normalized_variance_stability H F G

theorem totalVariation_le_exp {S : Set Ω} {D A B t d : ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ)
    (hS : MeasurableSet S) (hfin : μ S < ⊤)
    (hlocal : ∀ z ∈ S, |f z - g z| ≤ D * Real.exp (-d / t))
    (hleft : (∫ z in Sᶜ, |f z| ∂μ) ≤ A * Real.exp (-d / t))
    (hright : (∫ z in Sᶜ, |g z| ∂μ) ≤ B * Real.exp (-d / t)) :
    (SignedMeasure.totalVariation (μ.withDensityᵥ f - μ.withDensityᵥ g)).real univ ≤
      (D * μ.real S + A + B) * Real.exp (-d / t) := by
  rw [variation_eq_distance hf hg]
  exact integrated_total_variation_le_exp hf hg hS hfin hlocal hleft hright

variable {d : V5.Data} {P : V5.Potential d} {D : V5.Directions d}

/-- Equation (54) with the variation of the two joint measures as input. -/
theorem v5_density_flux_stability_tv (T : V5.Target d) (B : V5.Bounds P D)
    (hb : B.h < β) (htop : (β : WithTop ℝ) < B.betaMax) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ν : Measure (ℝ × ℝ)) [SFinite ν] (μ : Measure d.I) [SFinite μ]
      (f g : (ℝ × ℝ) × d.I → ℝ), Measurable f → Measurable g →
      Integrable f (ν.prod μ) → Integrable g (ν.prod μ) →
      (∀ᵐ u ∂ν, (observation (d := d) μ f g u).Admissible P) →
      Integrable (fun u => (observation (d := d) μ f g u).lyapunov P) ν →
      Integrable (fun u => ((observation (d := d) μ f g u).pair P 1).fluxGap) ν ∧
      (∫ u, ((observation (d := d) μ f g u).pair P 1).fluxGap ∂ν) ≤
        C * interpolate (fluxExponent B.h β)
          (∫ u, (observation (d := d) μ f g u).lyapunov P ∂ν)
          ((SignedMeasure.totalVariation
            ((ν.prod μ).withDensityᵥ f - (ν.prod μ).withDensityᵥ g)).real univ) := by
  obtain ⟨C,hC,h⟩ := v5_density_flux_stability T B hb htop
  refine ⟨C,hC,fun ν _ μ _ f g hf hg hif hig ha hi => ?_⟩
  rw [variation_eq_distance hif hig, distance,
    integral_prod _ (show Integrable (fun z => |f z - g z|) (ν.prod μ) from (hif.sub hig).abs)]
  exact h ν μ f g hf hg ha hi

end
end LSV.Calibration.Comparison
