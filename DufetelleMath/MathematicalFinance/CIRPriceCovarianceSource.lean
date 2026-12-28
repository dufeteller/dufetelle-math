/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPairedPhysicalSource
import DufetelleMath.MathematicalFinance.CIRSourceCoefficients

/-! The two normalized first-order product sources in the physical CIR norm. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (hT : 0 ≤ T)
  [∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) false)]
  [∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) true)]
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "U[" n "]" => cirPairedEnergyJet hν hr hT n
local notation "N[" n "," u "]" => cirPairedEnergyJetNorm hν hr hT n u
local notation "J[" b "," n "," u "]" => cirEnergyFibreSeq hν hr hT b n u

/-- Uniform combined bound for two normalized fluxes. The arguments z, p and x
are the original scalar multiplier norms and the paired state norm. -/
noncomputable def cirPairedPhysicalSourceBound (ν rate : ℝ) (n : ℕ)
    (a Q C z p x : ℝ) :=
  let D := |a| * (1+Q)
  let A := C + (2 : ℝ)^(n+1)*(C*Q)
  max (cirLightPhysicalSourceBound ν rate n |a| D z x + cirLightPhysicalSourceBound ν rate n C A p x)
    (cirHeavyPhysicalSourceBound ν rate n |a| D z x + cirHeavyPhysicalSourceBound ν rate n C A p x)

/-- In the physical domain of the reinforced inverse the horizontal price
channel and the vertical covariance channel have a common normalized source.
Here q is the price score, c the covariance coefficient, and s = n+1.
The two scalar multipliers may be chosen independently. -/
theorem cirPairedEnergyJet_priceCovarianceSource (n : ℕ) (hn : 2 ≤ n)
    (a₀ : ℝ) (z p : cirScalarBochnerJetDomain hT (n+1)) (u : U[n])
    {q c : ℕ → ℝ → ℝ → ℝ} {Q C : ℝ}
    (hq : IsCIRBoundedPriceJet τ q (n+1) Q) (hc : IsCIRBoundedPriceJet τ c (n+2) C) :
    let a := cirNormalizedPriceFactor ν rate a₀
    HasCIRPairedPhysicalSource hν hr n (cirScalarBochnerJet hT (n+1) z) (cirScalarBochnerJet hT (n+1) p)
      J[false,n+1,u.val.1] J[true,n,u.val.2] (cirConstantCoefficientJet a) (cirPriceSourceValueJet a q)
      c (cirCovarianceSourceValueJet c q)
      (cirPairedPhysicalSourceBound ν rate n a Q C (cirScalarTimeJetNorm (s := n+1) hT z)
        (cirScalarTimeJetNorm (s := n+1) hT p) N[n,u]) := by
  intro a
  exact hasCIRPairedPhysicalSource_of_pivots hν hr
    (cirPairedEnergyJet_firstOrderSource hν hr hT n hn z u
      (isCIRBoundedPriceJet_const τ (n+1) a) (isCIRBoundedPriceJet_priceValue a hq))
    (cirPairedEnergyJet_firstOrderSource hν hr hT n hn p u
      (hc.truncate (Nat.le_succ (n+1))) (isCIRBoundedPriceJet_covarianceValue hc hq))

end DufetelleMath.MathematicalFinance
