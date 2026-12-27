/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRLightTolerance
import DufetelleMath.MathematicalFinance.CIRSmallIncrementPhysical

/-! A shared scalar tolerance for the total state and marked lines. -/

open MeasureTheory

set_option autoImplicit false
set_option Elab.async false

namespace DufetelleMath.MathematicalFinance

variable {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) (ξ j : ℝ)
    [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]

theorem IsCIRLightTolerance.mono {a Q C κ ε η : ℝ}
    (h : IsCIRLightTolerance hν hr ξ j a Q C κ ε) (hle : η ≤ ε) :
    IsCIRLightTolerance hν hr ξ j a Q C κ η := by
  have hm := cirLightProfileBudget_nonneg a Q C
  have hk := cirSpatialCoefficientPerturbationConstant_nonneg hν hr ξ j false
    (cirLocalHorizontalFluxCoefficientMap hν hr j false) hm
  exact le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (show 5*η+7*η/2 ≤ 5*ε+7*ε/2 by linarith) hm) hk) h

/-- A prescribed positive upper bound can be imposed before choosing
the market ball and the stationary time interval. -/
theorem exists_cirLightTolerance_below (a Q C : ℝ) {κ η : ℝ}
    (hκ : 0 < κ) (hη : 0 < η) :
    ∃ ε, 0 < ε ∧ ε ≤ η ∧ IsCIRLightTolerance hν hr ξ j a Q C κ ε := by
  obtain ⟨ε,he,ht⟩ := exists_cirLightTolerance hν hr ξ j a Q C hκ
  exact ⟨min ε η,lt_min he hη,min_le_right _ _,
    IsCIRLightTolerance.mono hν hr ξ j ht (min_le_left _ _)⟩

end DufetelleMath.MathematicalFinance
