/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRFibreJetPair
import DufetelleMath.MathematicalFinance.CIRPricingReference

/-! Classical coefficient regularity at every pricing date. -/

open Filter MeasureTheory Set
open scoped ContDiff

set_option autoImplicit false
set_option Elab.async false

namespace DufetelleMath.MathematicalFinance

/-- Two price derivatives in the jet identities for Dirac clocks give a
continuously differentiable covariance on every slice. -/
theorem cirPricingCovariance_contDiff {c : ℕ → ℝ → ℝ → ℝ} {n : ℕ} {C : ℝ}
    (hc : ∀ τ : Measure ℝ, IsCIRBoundedPriceJet τ c (n+2) C)
    (t : ℝ) : ContDiff ℝ 1 (c 0 t) := by
  have hd := (hc (Measure.dirac t)).deriv
  rw [ae_dirac_eq, Filter.eventually_pure] at hd
  have h₀ (x : ℝ) : HasDerivAt (c 0 t) (c 1 t x) x := hd 0 (Nat.zero_lt_succ _) x
  refine contDiff_one_iff_deriv.mpr ⟨fun x => (h₀ x).differentiableAt,?_⟩
  rw [show deriv (c 0 t) = c 1 t from funext fun x => (h₀ x).deriv]
  exact continuous_iff_continuousAt.mpr fun x => (hd 1 (by omega) x).continuousAt

/-- Restricting observations to their actual pricing dates preserves both
logarithmic derivative identities and the moving reference. -/
theorem HasCIRPricingReference.reindex {T T₀ ν rate : ℝ}
    {Q : ℝ → ℝ → ℝ} {q c r : Icc (0 : ℝ) T₀ → ℝ → ℝ}
    {ι : Icc (0 : ℝ) T → Icc (0 : ℝ) T₀}
    (h : HasCIRPricingReference ν rate Q q c r ι) :
    HasCIRPricingReference ν rate Q (q ∘ ι) (c ∘ ι) (r ∘ ι) id := by
  exact h

end DufetelleMath.MathematicalFinance
