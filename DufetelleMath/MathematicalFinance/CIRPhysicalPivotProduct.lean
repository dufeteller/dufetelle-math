/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRTwoWeightPivotProduct
import DufetelleMath.MathematicalFinance.CIRPhysicalFibreProduct

/-! The weak product in both physical joint price-factor pivots. -/

open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (hT : 0 ≤ T)
  [∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) false)]
  [∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) true)]
local notation "P[" n "]" => cirPairedEnergyJet hν hr hT n
local notation "N[" n "," u "]" => cirPairedEnergyJetNorm hν hr hT n u
local notation "J[" b "," n "," u "]" => cirEnergyFibreSeq hν hr hT b n u

local notation "B[" n "," z "]" =>
  (cirScalarBandJetBudget * cirScalarTimeJetNorm (s := n+1) hT z)

/-- The order s = n+1 multiplier times √y u has weak price coordinates in
the physical joint pivots through s+1 and s, uniformly in the center. All
compact interior price-factor tests hold at almost every date. -/
theorem cirPairedEnergyJet_scalarPivotProduct (n : ℕ) (hn : 2 ≤ n)
    (z : cirScalarBochnerJetDomain hT (n+1)) (u : P[n]) :
    HasCIRTwoWeightPivotProduct hν hr (cirScalarBochnerJet hT (n+1) z)
      J[false,n+1,u.val.1] J[true,n,u.val.2] (n+1)
      (cirPriceBandReconstructionBound * cirLightFibreProductBound (n+1)
        B[n,z] (cirEnergyFibreBound ν rate false * N[n,u]) N[n,u])
      (cirPriceBandReconstructionBound * cirHeavyFibreProductBound (n+1)
        B[n,z] (cirEnergyFibreBound ν rate true * N[n,u])) :=
  hasCIRTwoWeightPivotProduct_of_fibres hν hr
    (cirPairedEnergyJet_scalarProduct hν hr hT n hn z u)

end DufetelleMath.MathematicalFinance
