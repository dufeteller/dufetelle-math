/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingProductSource
import DufetelleMath.MathematicalFinance.CIRProductSourceOperator

/-! Bilinear realization on the two physical weight levels. Equal budgets on the four coefficients specialize the existing two-channel estimate. -/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
namespace DufetelleMath.MathematicalFinance
open DufetelleMath.Analysis

set_option backward.isDefEq.respectTransparency false
variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (hT : 0 < T)
local notation "τ" => volume.restrict (Ioc 0 T)

theorem cirMovingProductSourceBound_eq (n : ℕ) {M : ℝ} (hM : 0 ≤ M) (z p x : ℝ) :
    cirPairedPhysicalSourceBound ν rate n M 0 M z p x =
      cirMovingProductSourceBound ν rate n M z p x := by
  simp only [cirPairedPhysicalSourceBound,cirMovingProductSourceBound,abs_of_nonneg hM,
    add_zero,mul_one,mul_zero]

variable [∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) false)]
  [∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) true)]

theorem cirMovingProductOperator (n : ℕ) (hn : 2 ≤ n)
    {b c d e : ℕ → ℝ → ℝ → ℝ} {M : ℝ}
    (hb : IsCIRBoundedPriceJet τ b (n+1) M) (hc : IsCIRBoundedPriceJet τ c (n+1) M)
    (hd : IsCIRBoundedPriceJet τ d (n+1) M) (he : IsCIRBoundedPriceJet τ e (n+1) M) :
    HasCIRProductSourceOperator hν hr hT n b c d e (cirPairedPhysicalSourceBudget ν rate n M 0 M) := by
  refine hasCIRProductSourceOperator_of_bound hν hr hT n M 0 M b c d e ?_
  intro z p x
  rw [cirMovingProductSourceBound_eq n hb.nonneg]
  exact cirMovingProductSource hν hr hT.le n hn z p x hb hc hd he

end DufetelleMath.MathematicalFinance
