/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPairedEnergyJetOperator

/-! Inherited normed structure of the physical two-weight energy jet. -/

open MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (hT : 0 ≤ T)
  [∀ j : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j : ℝ) false)]
  [∀ j : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j : ℝ) true)]

local notation "ν₀" => lt_trans zero_lt_one hν
local notation "A[" b "," n "]" => cirUniformTimeEnergyPriceNormedGroup ν₀ hr hT b n
local notation "D[" b "," n "]" => cirUniformTimeEnergyPriceNormedSpace ν₀ hr hT b n

private noncomputable abbrev stateClasses {X Y : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (S : Submodule ℝ (X × Y)) : Σ G : NormedAddCommGroup (S : Type),
      @NormedSpace ℝ (S : Type) _ G.toSeminormedAddCommGroup :=
  ⟨S.normedAddCommGroup,S.normedSpace⟩

/-- Inherited normed group and real normed space of the two-weight state. -/
noncomputable abbrev cirPairedEnergyJetStructure (n : ℕ) :=
  @stateClasses _ _ A[false,n+1] D[false,n+1] A[true,n] D[true,n]
    (cirTwoWeightTimeEnergyPriceSpace hν hr hT n)

end DufetelleMath.MathematicalFinance
