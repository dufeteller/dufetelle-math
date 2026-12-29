/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingScalarCoefficients
import Foundations.Analysis.WeakMarketJetBounds

/-! The weak market space supplies the spatial derivatives through the penultimate order with a Lipschitz bound at that order. -/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
namespace DufetelleMath.MathematicalFinance
open DufetelleMath.Analysis

variable {ι Θ : Type*} [MetricSpace Θ] {n : ℕ} {a₀ a₁ r B ν rate ξ : ℝ} [CompactSpace Θ]

theorem cirBoundedPriceDerivatives_of_weakMarket (u : C(Θ,weakMarketSpace n)) :
    CIRBoundedPriceDerivatives n ‖u‖ (fun t x => weakMarketContinuousJets Θ n u 0 t x) := by
  have he (k : ℕ) (hk : k ≤ n) (t : Θ) :
      iteratedDeriv k (fun x => weakMarketContinuousJets Θ n u 0 t x) =
        ⇑(weakMarketRepresentative n ⟨k,Nat.lt_succ_of_le hk⟩ (u t)) :=
    iteratedDeriv_weakMarketRepresentative n (u t) k hk
  constructor
  · intro k hk x
    simp only [he k hk]
    exact ((weakMarketRepresentative n ⟨k,Nat.lt_succ_of_le hk⟩).continuous.comp
      u.continuous).eval_const x
  · intro k hk t x
    rw [he k hk]
    exact (BoundedContinuousFunction.norm_coe_le_norm _ x).trans
      ((norm_weakMarketRepresentative_le n _ (u t)).trans (u.norm_coe_le_norm t))
  · intro k hk t
    rw [he k hk.le]
    exact fun x => (hasDerivAt_weakMarketRepresentative n ⟨k,hk⟩ (u t) x).differentiableAt
  · intro k hk t x y
    rw [he k hk]
    exact (weakMarketRepresentative_lipschitz n (u t) _ x y).trans
      (mul_le_mul_of_nonneg_right (u.norm_coe_le_norm t) (abs_nonneg _))

theorem hasCIRPriceDerivatives_of_weakMarket (u : C(Θ,weakMarketSpace n)) :
    HasCIRPriceDerivatives n (fun (_ : ι) t x => weakMarketContinuousJets Θ n u 0 t x) :=
  ⟨‖u‖,norm_nonneg u,fun _ => cirBoundedPriceDerivatives_of_weakMarket u⟩

end DufetelleMath.MathematicalFinance
