/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRBoundedSurfaceJets
import Foundations.Analysis.PointwisePriceProfileApproximation

/-! Sufficient regularity from pointwise time continuity and one more uniformly bounded spatial derivative. -/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
namespace DufetelleMath.MathematicalFinance
open DufetelleMath.Analysis

variable {Θ : Type*} [MetricSpace Θ] {M : ℝ} {n : ℕ}

theorem cirBoundedPriceDerivatives_of_pointwise (f : Θ → ℝ → ℝ) (hm : 0 ≤ M)
    (ht : ∀ x, Continuous (fun t => f t x))
    (hd : ∀ k < n+1, ∀ t, Differentiable ℝ (iteratedDeriv k (f t)))
    (hb : ∀ k ≤ n+1, ∀ t x, ‖iteratedDeriv k (f t) x‖ ≤ M) :
    CIRBoundedPriceDerivatives n M f := by
  refine ⟨fun k hk => continuous_pointwise_iteratedPriceDerivative f (n+1) hm ht hd hb k
    (Nat.lt_succ_of_le hk),fun k hk => hb k (hk.trans (Nat.le_succ n)),
    fun k hk => hd k (hk.trans (Nat.lt_succ_self n)),?_⟩
  intro k hk t x y
  rw [← Real.norm_eq_abs]
  refine Convex.norm_image_sub_le_of_norm_deriv_le (s := (univ : Set ℝ))
    (fun z _ => hd k (Nat.lt_succ_of_le hk) t z) ?_ convex_univ (mem_univ y) (mem_univ x)
  intro z _
  rw [← iteratedDeriv_succ]
  exact hb _ (Nat.succ_le_succ hk) t z

end DufetelleMath.MathematicalFinance
