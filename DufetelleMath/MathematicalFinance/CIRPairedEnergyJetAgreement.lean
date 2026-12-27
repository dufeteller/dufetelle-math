/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPairedEnergyJetExt

/-! Common time-energy coordinates of every physical pair of weak price jets. -/

open MeasureTheory Set

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

attribute [local instance] cirAgreementTimePriceGraphGroup cirAgreementTimePriceGraphSpace

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (hT : 0 ≤ T)
  [∀ j : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j : ℝ) false)]
  [∀ j : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j : ℝ) true)]

/-- Agreement between the light and heavy states, with their continuous pivot
traces, is intrinsic to the paired energy space at every common order. -/
theorem cirPairedEnergyJet_restrictHeavy (n : ℕ) (u : cirPairedEnergyJet hν hr hT n)
    (i : ℤ) (k : Fin (n+1)) :
    cirEnergyJetCoord hν hr hT false (n+1) k.castSucc i u.val.1 =
      cirTimeEnergy_restrictHeavy hν hr (i : ℝ) hT (cirEnergyJetCoord hν hr hT true n k i u.val.2) :=
  sub_eq_zero.mp (Set.mem_iInter₂.mp u.prop _ ⟨(k,i),rfl⟩)

end DufetelleMath.MathematicalFinance
