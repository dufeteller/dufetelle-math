/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.Comparison.V5Flux
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.VectorMeasure.WithDensity

/-!
# Comparing conditional laws with a common reference measure

Given two probability laws on the factor space one can take their sum as
a finite reference measure. Neither probability law has to dominate the
other. The same change of measure transports the Lyapunov cost and the
signed measures weighted by the coefficients in the flux comparison.
-/

open MeasureTheory
set_option autoImplicit false

namespace LSV.Calibration.Comparison
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A real-valued version of the Radon–Nikodym derivative of the law. -/
def lawDensity (ν μ : Measure Ω) (y : Ω) : ℝ := (ν.rnDeriv μ y).toReal

theorem measurable_lawDensity (ν μ : Measure Ω) : Measurable (lawDensity ν μ) :=
  (Measure.measurable_rnDeriv ν μ).ennreal_toReal

theorem lawDensity_nonneg (ν μ : Measure Ω) (y : Ω) : 0 ≤ lawDensity ν μ y :=
  ENNReal.toReal_nonneg

section

variable {ν μ : Measure Ω} [IsProbabilityMeasure ν] [IsFiniteMeasure μ]

/-- Transfer integrability in either direction, including for signed costs. -/
theorem integrable_mul_lawDensity_iff (h : ν ≪ μ) {R : Ω → ℝ} :
    Integrable (fun y => R y * lawDensity ν μ y) μ ↔ Integrable R ν := by
  simp_rw [lawDensity, mul_comm (R _)]
  exact integrable_toReal_rnDeriv_mul_iff h

theorem integrable_mul_lawDensity (h : ν ≪ μ) {R : Ω → ℝ} (hR : Integrable R ν) :
    Integrable (fun y => R y * lawDensity ν μ y) μ :=
  (integrable_mul_lawDensity_iff h).mpr hR

/-- Computing a moment against the common reference returns the original
integral against the law. -/
theorem integral_mul_lawDensity (h : ν ≪ μ) (R : Ω → ℝ) :
    (∫ y, R y * lawDensity ν μ y ∂μ) = ∫ y, R y ∂ν := by
  simp_rw [lawDensity, mul_comm (R _)]
  exact integral_toReal_rnDeriv_mul h

theorem integrable_lawDensity (h : ν ≪ μ) : Integrable (lawDensity ν μ) μ := by
  simpa only [one_mul] using integrable_mul_lawDensity h (integrable_const (1 : ℝ))

theorem integral_lawDensity (h : ν ≪ μ) : (∫ y, lawDensity ν μ y ∂μ) = 1 := by
  simpa using integral_mul_lawDensity h (fun _ => 1)

/-- The signed measure obtained from the real density recovers the law. -/
theorem withDensityᵥ_lawDensity (h : ν ≪ μ) :
    μ.withDensityᵥ (lawDensity ν μ) = ν.toSignedMeasure := by
  apply VectorMeasure.ext
  intro s hs
  rw [withDensityᵥ_apply (integrable_lawDensity h) hs,
    Measure.toSignedMeasure_apply_measurable hs]
  exact Measure.setIntegral_toReal_rnDeriv h s

/-- The weighted signed measures agree. In the nonintegrable case both
sides are zero by Mathlib's convention for vector densities. -/
theorem withDensityᵥ_mul_lawDensity (h : ν ≪ μ) (R : Ω → ℝ) :
    μ.withDensityᵥ (fun y => R y * lawDensity ν μ y) = ν.withDensityᵥ R := by
  by_cases hR : Integrable R ν
  · apply VectorMeasure.ext
    intro s hs
    rw [withDensityᵥ_apply (integrable_mul_lawDensity h hR) hs, withDensityᵥ_apply hR hs,
      ← integral_indicator hs, ← integral_indicator hs]
    have he : s.indicator (fun y => R y * lawDensity ν μ y) =
        (fun y => s.indicator R y * lawDensity ν μ y) := by
      funext y
      by_cases hy : y ∈ s <;> simp [hy]
    rw [he, integral_mul_lawDensity h]
  · have hn := mt (integrable_mul_lawDensity_iff h).mp hR
    simp only [Measure.withDensityᵥ, dite_eq_right hn, dite_eq_right hR]

end

variable {d : V5.Data} {ν μ : Measure d.I} [IsProbabilityMeasure ν] [IsFiniteMeasure μ]
  {R : d.I → ℝ}

/-- The density required by the V5 comparison follows from domination
and a finite cost integral under the original probability law. -/
theorem density_lawDensity (h : ν ≪ μ) (hR : Integrable R ν) :
    Density (d := d) μ R (lawDensity ν μ) :=
  ⟨lawDensity_nonneg ν μ, integrable_lawDensity h, integral_lawDensity h,
    integrable_mul_lawDensity h hR⟩

/-- For an arbitrary pair of probability laws the common reference can be
chosen separately at each observation by taking the sum of those laws. -/
theorem density_lawDensity_pair {ν₁ ν₂ : Measure d.I}
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    (h₁ : Integrable R ν₁) (h₂ : Integrable R ν₂) :
    Density (d := d) (ν₁ + ν₂) R (lawDensity ν₁ (ν₁ + ν₂)) ∧
    Density (d := d) (ν₁ + ν₂) R (lawDensity ν₂ (ν₁ + ν₂)) :=
  ⟨density_lawDensity (Measure.absolutelyContinuous_of_le (Measure.le_add_right le_rfl)) h₁,
    density_lawDensity (Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl)) h₂⟩

end
end LSV.Calibration.Comparison
