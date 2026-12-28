/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.WeakScalarPriceJetProductTests
import Foundations.Analysis.WeakVectorPriceJetLeibniz

/-! Weak price Leibniz identities for vector-valued fields through continuous linear tests. -/

open MeasureTheory
open scoped ContDiff

set_option autoImplicit false

namespace DufetelleMath.Analysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Continuous linear observations commute with the finite Leibniz expression. -/
theorem vectorPriceJetProduct_apply (L : E →L[ℝ] ℝ) (u : ℕ → ℝ → ℝ) (v : ℕ → ℝ → E) (k : ℕ) (x : ℝ) :
    L (vectorPriceJetProduct u v k x) = scalarPriceJetProduct u (fun d y => L (v d y)) k x := by
  simp only [vectorPriceJetProduct,scalarPriceJetProduct,map_sum,map_smul,smul_eq_mul]

/-- Any continuous linear observation with locally integrable weak jets sees the ordinary
Leibniz weak derivative of the scalar-vector product. -/
theorem vectorPriceJetProduct_weakTest {n k : ℕ} (hk : k < n)
    (L : E →L[ℝ] ℝ) (u : ℕ → ℝ → ℝ) (v : ℕ → ℝ → E)
    (hu : ∀ d ≤ n, LocallyIntegrable (u d) volume)
    (hv : ∀ d ≤ n, LocallyIntegrable (fun x => L (v d x)) volume)
    (hDu : ∀ d < n, ∀ (φ : ℝ → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ x, u (d+1) x*φ x) = -(∫ x, u d x*deriv φ x))
    (hDv : ∀ d < n, ∀ (φ : ℝ → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ x, L (v (d+1) x)*φ x) = -(∫ x, L (v d x)*deriv φ x))
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφC : HasCompactSupport φ) :
    (∫ x, L (vectorPriceJetProduct u v (k+1) x)*φ x) =
      -(∫ x, L (vectorPriceJetProduct u v k x)*deriv φ x) := by
  simpa only [vectorPriceJetProduct_apply] using
    scalarPriceJetProduct_weakTest hk u (fun d x => L (v d x)) hu hv hDu hDv φ hφ hφC

end DufetelleMath.Analysis
