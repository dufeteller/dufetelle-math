/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import LSV.Calibration.FluxEstimates.RegularisationResults
import LSV.Calibration.FluxEstimates.StabilityExponent

open MeasureTheory Filter

namespace LSV.FluxEstimates

noncomputable section

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
variable {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]

/-- On a space-time slab the integrated masses equal the slab length.
This specialization gives its exact square-root factor for the mixed flux. -/
theorem mixed_flux_common_mass (P Q : DensityData μ ν)
    (m : ℝ) (hp : (∫ z, P.p z ∂μ.prod ν) = m)
    (hq : (∫ z, Q.p z ∂μ.prod ν) = m) :
    (∫ z, |Real.sqrt (P.F z * P.p z) - Real.sqrt (Q.F z * Q.p z)| ∂μ.prod ν) ≤
      Real.sqrt m * (Real.sqrt (∫ z, |P.F z - Q.F z| ∂μ.prod ν) +
        Real.sqrt (∫ z, |P.p z - Q.p z| ∂μ.prod ν)) := by
  simpa only [hp, hq, mul_add, mul_comm] using mixed_flux_finite_mass P Q

/-- A probability density at almost every time has integrated mass equal to
the duration of the slab. The x and y measures can both be infinite. -/
theorem density_mass_on_time_slab (δ T : ℝ) (hδT : δ ≤ T)
    (P : DensityData
      ((volume.restrict (Set.Icc δ T)).prod μ) ν)
    (hP : ∀ᵐ t ∂volume.restrict (Set.Icc δ T), (∫ x, P.q (t, x) ∂μ) = 1) :
    (∫ z, P.p z ∂((volume.restrict (Set.Icc δ T)).prod μ).prod ν) = T - δ := by
  let κ : Measure ℝ := volume.restrict (Set.Icc δ T)
  change (∫ z, P.p z ∂(κ.prod μ).prod ν) = _
  rw [integral_prod P.p P.ip]
  change (∫ u, P.q u ∂κ.prod μ) = _
  rw [integral_prod P.q P.q_integrable, integral_congr_ae hP, integral_const, smul_eq_mul,
    mul_one]
  rw [Measure.real_def]
  simp [κ, Measure.restrict_apply, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hδT)]

/-- The factor on a slab is the square root of the actual duration. -/
theorem mixed_flux_on_time_slab (δ T : ℝ) (hδT : δ ≤ T)
    (P Q : DensityData
      ((volume.restrict (Set.Icc δ T)).prod μ) ν)
    (hP : ∀ᵐ t ∂volume.restrict (Set.Icc δ T), (∫ x, P.q (t, x) ∂μ) = 1)
    (hQ : ∀ᵐ t ∂volume.restrict (Set.Icc δ T), (∫ x, Q.q (t, x) ∂μ) = 1) :
    let κ := volume.restrict (Set.Icc δ T)
    (∫ z, |Real.sqrt (P.F z * P.p z) - Real.sqrt (Q.F z * Q.p z)| ∂(κ.prod μ).prod ν) ≤
      Real.sqrt (T - δ) *
        (Real.sqrt (∫ z, |P.F z - Q.F z| ∂(κ.prod μ).prod ν) +
          Real.sqrt (∫ z, |P.p z - Q.p z| ∂(κ.prod μ).prod ν)) :=
  mixed_flux_common_mass P Q (T - δ)
    (density_mass_on_time_slab δ T hδT P hP) (density_mass_on_time_slab δ T hδT Q hQ)

/-- All positive and inverse moments give every exponent strictly between zero
and one. The selected moment orders depend only on the exponent. The
coefficient is displayed explicitly so that uniform moment bounds apply. -/
theorem calibrated_stability_every_exponent
    (P Q : DensityData μ ν) (η : ℝ)
    (hη : 0 < η) (hη1 : η < 1) (hv : P.v = Q.v)
    (hB : ∀ β : ℝ, 0 < β → Integrable (P.inverseBudget β) (μ.prod ν))
    (hA : ∀ r : ℝ, 1 < r → Integrable (fun z => (P.v z) ^ r * (P.p z + Q.p z)) (μ.prod ν)) :
    ∃ β r : ℝ, 0 < β ∧ 1 < r ∧ β * (r - 1) / (r * (1 + β)) = η ∧
      (∫ z, |P.f z / P.M z.1 - Q.f z / Q.M z.1| ∂μ.prod ν) ≤
        (∫ x, |P.q x - Q.q x| ∂μ) +
        2 * (∫ z, P.inverseBudget β z ∂μ.prod ν) ^ (1 / (1 + β)) *
        (∫ z, (P.v z) ^ r * (P.p z + Q.p z) ∂μ.prod ν) ^ (β / (r * (1 + β))) *
        (∫ z, |P.p z - Q.p z| ∂μ.prod ν) ^ η := by
  obtain ⟨β, r, hβ, hr, hExp⟩ := stability_exponent_eq η hη hη1
  refine ⟨β, r, hβ, hr, hExp, ?_⟩
  have hh := calibrated_common_variance_stability P Q β r hβ hr hv (hB β hβ) (hA r hr)
  rwa [hExp] at hh

end

end LSV.FluxEstimates
