/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPairedFibreProduct
import DufetelleMath.MathematicalFinance.CIRUniformScalarProductInput

/-! Uniform two-weight product with the actual CIR scalar and energy norms. -/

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

/-- For scalar order s = n+1, the product of a scalar multiplier by √y times
a physical state has compatible weak price jets through s+1 and s. The bounds
depend only on the two original norms, n, the shape and the rate. -/
theorem cirPairedEnergyJet_scalarProduct (n : ℕ) (hn : 2 ≤ n)
    (z : cirScalarBochnerJetDomain hT (n+1)) (u : P[n]) :
    HasCIRTwoWeightFibreProduct (cirScalarBochnerJet hT (n+1) z)
      J[false,n+1,u.val.1] J[true,n,u.val.2] (cirFactorFibreRestrictHeavy ν rate) (n+1)
      (cirLightFibreProductBound (n+1) B[n,z] (cirEnergyFibreBound ν rate false * N[n,u]) N[n,u])
      (cirHeavyFibreProductBound (n+1) B[n,z] (cirEnergyFibreBound ν rate true * N[n,u])) :=
  hasCIRTwoWeightFibreProduct_of_pair hν hr hT n hn
    (mul_nonneg cirScalarBandJetBudget_nonneg (cirScalarBandJetNorm_nonneg hT (n+1) z))
    (isCIRScalarProductInput_of_uniform hT (n+1) z) u

end DufetelleMath.MathematicalFinance
