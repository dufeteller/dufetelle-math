/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.ExponentialOUProductObstruction

/-! The exact Gaussian splice on the noise reserved after a physical window. -/

open MeasureTheory ProbabilityTheory
open scoped NNReal

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

/-- Tilting the free cell in its physical coordinates by the required
displacement shifts the centered Gaussian by that displacement. -/
theorem gaussianWindowSplice_density_eq {A : ℝ≥0} (hA : A ≠ 0) (δ x : ℝ) :
    Real.exp (δ*x/(A:ℝ)-δ^2/(2*(A:ℝ)))*gaussianPDFReal 0 A x =
      gaussianPDFReal δ A x := by
  have hA₀ : (A:ℝ) ≠ 0 := by exact_mod_cast hA
  have h := expOUNormalizedVariance_mul_gaussianPDF hA (δ/(A:ℝ)) x
  unfold expOUNormalizedVariance at h
  rw [div_mul_cancel₀ _ hA₀] at h
  convert h using 2
  congr 1
  field_simp [hA₀]

/-- The Gaussian splice implements exactly the translated observation
on every measurable payoff. Using Bochner integrals gives the identity
also when the payoff is defined only almost everywhere. -/
theorem gaussianWindowSplice_integral_eq {A : ℝ≥0} (hA : A ≠ 0) (δ : ℝ)
    (payoff : ℝ → ℝ) (hP : Measurable payoff) :
    (∫ x, Real.exp (δ*x/(A:ℝ)-δ^2/(2*(A:ℝ)))*payoff x ∂gaussianReal 0 A) =
      ∫ x, payoff (x+δ) ∂gaussianReal 0 A := by
  rw [integral_gaussianReal_eq_integral_smul hA]
  calc
    _ = ∫ x, gaussianPDFReal δ A x • payoff x := by
      apply integral_congr_ae
      exact ae_of_all _ (fun x => by
        change gaussianPDFReal 0 A x • (Real.exp (δ*x/(A:ℝ)-δ^2/(2*(A:ℝ)))*payoff x) =
          gaussianPDFReal δ A x • payoff x
        rw [smul_eq_mul,smul_eq_mul,
          ← mul_assoc, mul_comm (gaussianPDFReal 0 A x),
          gaussianWindowSplice_density_eq hA])
    _ = ∫ x, payoff x ∂gaussianReal δ A := (integral_gaussianReal_eq_integral_smul hA).symm
    _ = _ := by
      rw [show gaussianReal δ A = (gaussianReal 0 A).map (fun x => x+δ) by
        rw [gaussianReal_map_add_const,zero_add]]
      exact integral_map (measurable_id.add_const δ).aemeasurable hP.aestronglyMeasurable

end DufetelleMath.MathematicalFinance
