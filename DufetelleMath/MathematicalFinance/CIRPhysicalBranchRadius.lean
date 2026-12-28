/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPositiveFixedPoint
import DufetelleMath.MathematicalFinance.CIRPairedMomentLinear
import DufetelleMath.MathematicalFinance.CIRScalarPriceTimeAlgebra
import DufetelleMath.MathematicalFinance.CIRPairedSourceBudget

/-! Common physical radii chosen before the duration of the branch. -/

set_option autoImplicit false
set_option Elab.async false

namespace DufetelleMath.MathematicalFinance

open BanachLSV

/-- The factor between the original scalar norm and the Banach algebra norm
does not depend on the time interval. -/
noncomputable def cirRescaledMomentBudget (ν : ℝ) (n : ℕ) :=
  max 1 (cirUniformScalarPriceProductBudget (n+1)) *
    max (cirPairedMomentBudget (n+1) 1 (Real.sqrt (ν/(ν-1))))
      (cirPairedMomentBudget (n+1) (Real.sqrt (1+1/ν)) 1)

theorem cirRescaledMomentBudget_nonneg (ν : ℝ) (n : ℕ) : 0 ≤ cirRescaledMomentBudget ν n :=
  mul_nonneg (zero_le_one.trans (le_max_left _ _))
    (zero_le_one.trans ((le_max_left _ _).trans (le_max_left _ _)))

variable {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate)

/-- All constants are scalar bounds fixed before choosing the initial interval. -/
def IsCIRPhysicalBranchRadius (n : ℕ) (a₀ Q C H r d ε : ℝ) : Prop :=
  let a := cirNormalizedPriceFactor ν rate a₀
  IsCIRBranchRadius (cirRescaledMomentBudget ν n)
    (H*cirPairedPureSourceBudget hν hr n a Q C)
    (H*cirPairedPhysicalSourceBudget ν rate n a Q C) r d ε

theorem exists_cirPhysicalBranchRadius (n : ℕ) (a₀ Q C : ℝ) {H R : ℝ} (hH : 0 ≤ H) (hR : 0 < R) :
    ∃ r d ε, IsCIRPhysicalBranchRadius hν hr n a₀ Q C H r d ε ∧ r ≤ R :=
  exists_cirBranchRadius (cirRescaledMomentBudget_nonneg ν n)
    (mul_nonneg hH (cirPairedPureSourceBudget_nonneg hν hr n _ Q C))
    (mul_nonneg hH (cirPairedPhysicalSourceBudget_nonneg ν rate n _ Q C)) hR

/-- The entire family of shorter initial intervals obeys the same forcing budget. -/
theorem exists_cirShortDuration {T₀ H C ε : ℝ} (hT₀ : 0 < T₀) (hH : 0 ≤ H) (hC : 0 ≤ C)
    (hε : 0 < ε) :
    ∃ τ : ℝ, 0 < τ ∧ τ ≤ T₀ ∧ ∀ t : ℝ, t ≤ τ → H*(C*Real.sqrt t) ≤ ε := by
  let a := ε/(H*C+1)
  have ha : 0 < a := by unfold a; positivity
  have he : (H*C+1)*a = ε := mul_div_cancel₀ _ (by positivity)
  refine ⟨min T₀ (a^2),lt_min hT₀ (by positivity),min_le_left _ _,fun t ht => ?_⟩
  have hs : Real.sqrt t ≤ a := (Real.sqrt_le_sqrt (ht.trans (min_le_right _ _))).trans_eq
    (Real.sqrt_sq ha.le)
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_left hs (mul_nonneg hH hC)).trans (by linarith)

end DufetelleMath.MathematicalFinance
