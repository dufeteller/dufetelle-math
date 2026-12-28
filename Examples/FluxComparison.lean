/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.Comparison.TotalVariation

/-!
# Exponential flux comparison from the variation of joint laws
This application uses Romain Dufetelle’s DufetelleMath 2.4.0 and the V5
normalization in *Exact Calibration of Local Stochastic Volatility Models*,
§2.1–2.2 (https://doi.org/10.5281/zenodo.25661614).

The comparison constant is independent of the time scale, the two reference
measures and the choice of conditional densities. The variation used here is
the mass of the full variation measure. The exponent in the decay rate is
multiplied by `min (1 - 1/h) ((1 - 1/(2*h)) * (1 - 1/β))`.
-/

open MeasureTheory Set
open LSV.Calibration LSV.Calibration.Comparison

set_option autoImplicit false

namespace LSV.Examples

private theorem interpolate_le_exp
    {α L δ K A c t : ℝ} (hα : 0 ≤ α) (hα' : α ≤ 1) (hA : 0 ≤ A)
    (hL : 0 ≤ L) (hLK : L ≤ K) (hδ : 0 ≤ δ) (hdecay : δ ≤ A * Real.exp (-c / t)) :
    interpolate α L δ ≤ K ^ (1 - α) * A ^ α * Real.exp (-(α * c) / t) := by
  unfold interpolate
  refine (mul_le_mul (Real.rpow_le_rpow hL hLK (sub_nonneg.mpr hα'))
    (Real.rpow_le_rpow hδ hdecay hα) (Real.rpow_nonneg hδ _)
    (Real.rpow_nonneg (hL.trans hLK) _)).trans ?_
  rw [Real.mul_rpow hA (Real.exp_pos _).le, ← Real.exp_mul,
    show -c / t * α = -(α * c) / t by ring, mul_assoc]

/-- A uniform Lyapunov bound and exponentially small joint total variation
imply an exponentially small integrated flux, at a strictly positive rate
smaller than the rate of the total variation. -/
theorem integrated_flux_exp_of_joint_tv
    {d : V5.Data} {P : V5.Potential d} {D : V5.Directions d}
    (T : V5.Target d) (B : V5.Bounds P D) {β A c : ℝ} (K : ℝ)
    (hb : B.h < β) (htop : (β : WithTop ℝ) < B.betaMax)
    (hA : 0 ≤ A) (hc : 0 < c) :
    0 < fluxExponent B.h β * c ∧ fluxExponent B.h β * c < c ∧
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t →
      ∀ (ν : Measure (ℝ × ℝ)) [SFinite ν] (μ : Measure d.I) [SFinite μ]
        (f g : (ℝ × ℝ) × d.I → ℝ), Measurable f → Measurable g →
      Integrable f (ν.prod μ) → Integrable g (ν.prod μ) →
      (∀ᵐ u ∂ν, (observation (d := d) μ f g u).Admissible P) →
      Integrable (fun u => (observation (d := d) μ f g u).lyapunov P) ν →
      (∫ u, (observation (d := d) μ f g u).lyapunov P ∂ν) ≤ K →
      (SignedMeasure.totalVariation
        ((ν.prod μ).withDensityᵥ f - (ν.prod μ).withDensityᵥ g)).real univ ≤
        A * Real.exp (-c / t) →
      Integrable (fun u => ((observation (d := d) μ f g u).pair P 1).fluxGap) ν ∧
      (∫ u, ((observation (d := d) μ f g u).pair P 1).fluxGap ∂ν) ≤
        C * K ^ (1 - fluxExponent B.h β) * A ^ (fluxExponent B.h β) *
          Real.exp (-(fluxExponent B.h β * c) / t) := by
  obtain ⟨hα, h₁, h₂, h₃⟩ := fluxExponent_bounds B.one_lt hb
  have hα' := (h₁.trans h₂).trans_lt h₃
  obtain ⟨C, hC, h⟩ := v5_density_flux_stability_tv T B hb htop
  refine ⟨mul_pos hα hc, mul_lt_of_lt_one_left hc hα', C, hC, ?_⟩
  intro t _ ν _ μ _ f g hf hg hif hig ha hi hK htv
  obtain ⟨hint, hflux⟩ := h ν μ f g hf hg hif hig ha hi
  have hL : 0 ≤ ∫ u, (observation (d := d) μ f g u).lyapunov P ∂ν := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [ha] with u hu
    have hr (y : d.I) : 0 ≤ P.R (u.1, y.val) :=
      zero_le_one.trans ((P.lower _ hu.time _ y.property).trans (P.upper _ hu.time _ y.property))
    exact add_nonneg
      (integral_nonneg fun y => mul_nonneg (hr y) (hu.first.nonneg y))
      (integral_nonneg fun y => mul_nonneg (hr y) (hu.second.nonneg y))
  refine ⟨hint, hflux.trans ?_⟩
  have he := interpolate_le_exp hα.le hα'.le hA hL hK measureReal_nonneg htv
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left he hC.le

end LSV.Examples
