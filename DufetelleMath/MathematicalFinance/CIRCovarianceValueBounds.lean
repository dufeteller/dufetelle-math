/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRGaussianPriceJets
import DufetelleMath.MathematicalFinance.CIRPointwiseCovarianceJet

/-! Joint measurability and pointwise bounds for the reference covariance values. -/

open Filter MeasureTheory Set

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false

namespace DufetelleMath.MathematicalFinance

private theorem covarianceValueBounds_of_all_measures {c : ℕ → ℝ → ℝ → ℝ} {n : ℕ} {C : ℝ}
    (h : ∀ τ : Measure ℝ, IsCIRBoundedPriceJet τ c n C) :
    Measurable (fun tx : ℝ × ℝ => c 0 tx.1 tx.2) ∧
      ∃ B : ℝ, 0 ≤ B ∧ ∀ t x, |c 0 t x| ≤ B := by
  refine ⟨(h volume).measurable 0 (Nat.zero_le _),C,(h volume).nonneg,?_⟩
  intro t x
  have hb := (h (Measure.dirac t)).bound
  rw [ae_dirac_eq,Filter.eventually_pure] at hb
  exact hb 0 (Nat.zero_le _) x

variable {a b T₀ : ℝ}

/-- The compensated covariance is measurable and bounded on the whole
time-price plane, including the constant extensions at both ends. -/
theorem cirGaussianCovarianceJet_value_bounds (ha : 0 ≤ a) (hb : 1 ≤ b) (hT₀ : 0 ≤ T₀) (ν : ℝ) :
    let c := cirGaussianCovarianceJet ha hb hT₀ ν
    Measurable (fun tx : ℝ × ℝ => c 0 tx.1 tx.2) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ t x, |c 0 t x| ≤ C := by
  obtain ⟨_,C,_,_,h⟩ := exists_cirGaussianPriceJets ha hb ν 0
  exact covarianceValueBounds_of_all_measures (n := 0+1) (C := C) (fun τ => (h hT₀ τ).2)

/-- The stationary covariance has the same global control under pointwise
continuity in time and the given price-derivative bounds. -/
theorem cirPointwiseCovarianceJet_value_bounds (ν rate a ξ : ℝ) (hT₀ : 0 ≤ T₀)
    (ρ : Icc (0 : ℝ) T₀ → ℝ → ℝ) (ht : ∀ x, Continuous (fun t => ρ t x))
    (s : ℕ) {M : ℝ} (hM : 0 ≤ M)
    (hρ : ∀ k < s+3, ∀ t, Differentiable ℝ (iteratedDeriv k (ρ t)))
    (hρB : ∀ k ≤ s+3, ∀ t x, ‖iteratedDeriv k (ρ t) x‖ ≤ M) :
    let c := cirPointwiseCovarianceJet ν rate a ξ hT₀ ρ
    Measurable (fun tx : ℝ × ℝ => c 0 tx.1 tx.2) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ t x, |c 0 t x| ≤ C :=
  covarianceValueBounds_of_all_measures
    (fun τ => isCIRBoundedPriceJet_pointwiseCovariance τ ν rate a ξ hT₀ ρ ht s hM hρ hρB)

end DufetelleMath.MathematicalFinance
