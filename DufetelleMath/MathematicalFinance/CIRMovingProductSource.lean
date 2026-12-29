/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPriceCovarianceSource

/-! Two normalized product currents with four spatially varying coefficients on the physical state pair. -/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
namespace DufetelleMath.MathematicalFinance
open DufetelleMath.Analysis

open ProbabilityTheory
set_option backward.isDefEq.respectTransparency false
variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (hT : 0 ≤ T)
  [∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) false)]
  [∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) true)]
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "U[" n "]" => cirPairedEnergyJet hν hr hT n
local notation "N[" n "," u "]" => cirPairedEnergyJetNorm hν hr hT n u
local notation "J[" b "," n "," u "]" => cirEnergyFibreSeq hν hr hT b n u

noncomputable def cirMovingProductSourceBound (ν rate : ℝ) (n : ℕ) (M z p x : ℝ) :=
  max (cirLightPhysicalSourceBound ν rate n M M z x + cirLightPhysicalSourceBound ν rate n M M p x)
    (cirHeavyPhysicalSourceBound ν rate n M M z x + cirHeavyPhysicalSourceBound ν rate n M M p x)

def HasCIRMovingProductEstimate (n : ℕ)
    (z p : cirScalarBochnerJetDomain hT (n+1)) (u : U[n])
    (b c d e : ℕ → ℝ → ℝ → ℝ) (M : ℝ) : Prop :=
    HasCIRPairedPhysicalSource hν hr n (cirScalarBochnerJet hT (n+1) z) (cirScalarBochnerJet hT (n+1) p)
      J[false,n+1,u.val.1] J[true,n,u.val.2] b c d e
      (cirMovingProductSourceBound ν rate n M (cirScalarTimeJetNorm (s := n+1) hT z)
        (cirScalarTimeJetNorm (s := n+1) hT p) N[n,u])

theorem cirMovingProductSource (n : ℕ) (hn : 2 ≤ n)
    (z p : cirScalarBochnerJetDomain hT (n+1)) (u : U[n])
    {b c d e : ℕ → ℝ → ℝ → ℝ} {M : ℝ}
    (hb : IsCIRBoundedPriceJet τ b (n+1) M) (hc : IsCIRBoundedPriceJet τ c (n+1) M)
    (hd : IsCIRBoundedPriceJet τ d (n+1) M) (he : IsCIRBoundedPriceJet τ e (n+1) M) :
    HasCIRMovingProductEstimate hν hr hT n z p u b c d e M :=
  hasCIRPairedPhysicalSource_of_pivots hν hr
    (cirPairedEnergyJet_firstOrderSource hν hr hT n hn z u hb hc)
    (cirPairedEnergyJet_firstOrderSource hν hr hT n hn p u hd he)

end DufetelleMath.MathematicalFinance
