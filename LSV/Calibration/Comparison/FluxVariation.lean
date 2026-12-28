/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.Comparison.TotalVariation

/-!
# Variation masses of the four physical flux differences

The density of each mixed flux includes the square root of the local
variance. Each price and mixed flux uses its own normalization.
-/

open MeasureTheory Set Real

set_option autoImplicit false

namespace LSV.Calibration.Comparison

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Mass of the total variation measure of the signed difference. -/
def tvGap (P Q : SignedMeasure Ω) : ℝ :=
  (SignedMeasure.totalVariation (P - Q)).real univ

/-- Integrability of the four physical flux densities under one law. -/
structure FluxIntegrable (μ : Measure Ω) (a : ℝ) (V b η ρ f : Ω → ℝ) (M : ℝ) : Prop where
  price : Integrable (fun y => (a * (V y / M)) * f y) μ
  drift : Integrable (fun y => b y * f y) μ
  factor : Integrable (fun y => η y ^ 2 * f y) μ
  mixed : Integrable (fun y => (ρ y * η y * √(a * (V y / M))) * f y) μ

omit [MeasurableSpace Ω] in
private theorem fluxCost_eq_abs_sum {a M N : ℝ} (ha : 0 ≤ a)
    (V b η ρ f g : Ω → ℝ) (y : Ω) :
    fluxCost a V b η ρ f g M N y =
      |(a * (V y / M)) * f y - (a * (V y / N)) * g y| +
      |b y * f y - b y * g y| + |η y ^ 2 * f y - η y ^ 2 * g y| +
      |(ρ y * η y * √(a * (V y / M))) * f y -
        (ρ y * η y * √(a * (V y / N))) * g y| := by
  have hm (r s : ℝ) :
      ρ y * η y * √(a * (V y / r)) * s = √a * (ρ y * η y * √(V y / r) * s) := by
    rw [Real.sqrt_mul ha]
    ring
  unfold fluxCost
  rw [hm M, hm N, mul_assoc a, mul_assoc a, ← mul_sub a, ← mul_sub (b y),
    ← mul_sub (η y ^ 2), ← mul_sub (√a), abs_mul a, abs_mul (b y), abs_mul (η y ^ 2),
    abs_mul (√a), abs_of_nonneg ha, abs_of_nonneg (sq_nonneg (η y)),
    abs_of_nonneg (Real.sqrt_nonneg a)]
  ring

/-- The integrated comparison cost is exactly the sum of the four variation
masses, with no factor of one half. -/
theorem fluxGap_eq_variations {μ : Measure Ω} {a M N : ℝ} {V b η ρ f g : Ω → ℝ}
    (ha : 0 ≤ a) (F : FluxIntegrable μ a V b η ρ f M)
    (G : FluxIntegrable μ a V b η ρ g N) :
    (∫ y, fluxCost a V b η ρ f g M N y ∂μ) =
      tvGap (μ.withDensityᵥ (fun y => (a * (V y / M)) * f y))
        (μ.withDensityᵥ (fun y => (a * (V y / N)) * g y)) +
      tvGap (μ.withDensityᵥ (fun y => b y * f y))
        (μ.withDensityᵥ (fun y => b y * g y)) +
      tvGap (μ.withDensityᵥ (fun y => η y ^ 2 * f y))
        (μ.withDensityᵥ (fun y => η y ^ 2 * g y)) +
      tvGap (μ.withDensityᵥ (fun y => (ρ y * η y * √(a * (V y / M))) * f y))
        (μ.withDensityᵥ (fun y => (ρ y * η y * √(a * (V y / N))) * g y)) := by
  unfold tvGap
  rw [variation_eq_distance F.price G.price, variation_eq_distance F.drift G.drift,
    variation_eq_distance F.factor G.factor, variation_eq_distance F.mixed G.mixed]
  unfold distance
  have hp := (F.price.sub G.price).abs
  have hd := (F.drift.sub G.drift).abs
  have hf := (F.factor.sub G.factor).abs
  have hm := (F.mixed.sub G.mixed).abs
  simp only [Pi.sub_def] at hp hd hf hm
  rw [← integral_add hp hd]
  have hpd := hp.add hd
  simp only [Pi.add_def] at hpd
  rw [← integral_add hpd hf]
  have hpdf := hpd.add hf
  simp only [Pi.add_def] at hpdf
  rw [← integral_add hpdf hm]
  exact integral_congr_ae (ae_of_all _ (fluxCost_eq_abs_sum ha V b η ρ f g))

end

end LSV.Calibration.Comparison
