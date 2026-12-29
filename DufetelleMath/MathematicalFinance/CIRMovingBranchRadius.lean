/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingCenterSource
import DufetelleMath.MathematicalFinance.CIRPhysicalBranchRadius

/-! Uniform fixed point radii and small forcing on the moving time window. -/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
namespace DufetelleMath.MathematicalFinance
open DufetelleMath.Analysis

open BanachLSV
variable {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate)

def IsCIRMovingBranchRadius (n : ℕ) (M H r d ε : ℝ) : Prop :=
  IsCIRBranchRadius (cirRescaledMomentBudget ν n)
    (H*cirMovingPureSourceBudget hν hr n M)
    (H*cirPairedPhysicalSourceBudget ν rate n M 0 M) r d ε

theorem exists_cirMovingBranchRadius (n : ℕ) (M : ℝ) {H R : ℝ} (hH : 0 ≤ H) (hR : 0 < R) :
    ∃ r d ε, IsCIRMovingBranchRadius hν hr n M H r d ε ∧ r ≤ R :=
  exists_cirBranchRadius (cirRescaledMomentBudget_nonneg ν n)
    (mul_nonneg hH (cirMovingPureSourceBudget_nonneg hν hr n M))
    (mul_nonneg hH (cirPairedPhysicalSourceBudget_nonneg ν rate n M 0 M)) hR

/-- Uniform state and market radii and an initial interval where the
inhomogeneous reference flux satisfies the forcing constraint. -/
theorem exists_cirMovingBranchWindow (n : ℕ) (M : ℝ) {H R T : ℝ}
    (hH : 0 ≤ H) (hR : 0 < R) (hT : 0 < T) :
    ∃ r d ε τ, IsCIRMovingBranchRadius hν hr n M H r d ε ∧ r ≤ R ∧
      0 < τ ∧ τ ≤ T ∧ ∀ t : ℝ, t ≤ τ → H*(cirMovingCenterBudget hν hr n M * Real.sqrt t) ≤ ε := by
  obtain ⟨r,d,ε,hrad,hr'⟩ := exists_cirMovingBranchRadius hν hr n M hH hR
  obtain ⟨τ,hτ,hle,hsmall⟩ := exists_cirShortDuration hT hH
    (cirMovingCenterBudget_nonneg hν hr n M) hrad.1.forcing_pos
  exact ⟨r,d,ε,τ,hrad,hr',hτ,hle,hsmall⟩

end DufetelleMath.MathematicalFinance
