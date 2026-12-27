/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPairedMomentLinear
import DufetelleMath.MathematicalFinance.CIRRelativeScalarMomentProfiles

/-! The two calibration coordinates as operators on the physical state. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal ContDiff

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (hT : 0 < T)
  [∀ j : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j : ℝ) false)]
  [∀ j : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j : ℝ) true)]

/-- πu, including the horizontal derivative measured with π(1/m). -/
theorem cirPairedEnergyJet_marginalMoment (n : ℕ) :
    HasCIRPairedMoment hν hr hT n (cirRelativeMarginalScalarMomentProfiles hν hr).1
      (cirPairedMomentBudget (n+1) 1 (Real.sqrt (ν/(ν-1)))) := by
  obtain ⟨hp,hx,he,ha,hd⟩ := cirRelativeMarginalScalarMomentProfiles hν hr
  have H := hasCIRPairedMoment_of_profile hν hr hT n contDiff_const hp hx he
  rw [ha,hd,Real.sqrt_one] at H
  exact H

/-- π(mu), with the exact gamma second moment and πm = 1. -/
theorem cirPairedEnergyJet_factorMoment (n : ℕ) :
    HasCIRPairedMoment hν hr hT n (cirRelativeFactorScalarMomentProfiles hν hr).1
      (cirPairedMomentBudget (n+1) (Real.sqrt (1+1/ν)) 1) := by
  obtain ⟨hp,hx,he,ha,hd⟩ := cirRelativeFactorScalarMomentProfiles hν hr
  have hs : ContDiff ℝ ∞ (fun y : ℝ => rate*y/ν) := (contDiff_const.mul contDiff_id).div_const ν
  have H := hasCIRPairedMoment_of_profile hν hr hT n hs hp hx he
  rw [ha,hd,Real.sqrt_one] at H
  exact H

end DufetelleMath.MathematicalFinance
