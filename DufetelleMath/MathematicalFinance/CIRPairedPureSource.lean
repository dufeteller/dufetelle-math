/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPairedFluxAssembly
import DufetelleMath.MathematicalFinance.CIRPurePivotSource
import DufetelleMath.MathematicalFinance.CIRSourceCoefficients

/-! Paired sources for the scalar terms independent of the physical state. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

local instance : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (hT : 0 ≤ T)
local notation "μ[" j "," w "]" => cirEnergyMeasure ν rate j w
local notation "P[" j "," w "]" => (Lp ℝ 2 μ[j,w] : Type)

variable [∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) false)]
    [∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) true)]
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "Y[" b "]" => (∀ i : ℤ, ℕ → Lp P[(i : ℝ),b] 2 τ)
local notation "W[" n "]" => cirPairedFluxJet (T := T) hν hr n
local notation "G[" b "," n "]" => RealizesCIRFluxPair (T := T) hν hr b n
local notation "L[" w "]" => ‖cirSquareRootGammaFibre hν hr w‖
local notation "N[" k "," z "]" => cirScalarTimeJetNorm (s := k) hT z

/-- Scalar contributions to the two normalized fluxes. -/
def HasCIRPairedPureSource (n : ℕ) (z p : cirScalarBochnerJetDomain hT (n+1))
    (b c d e : ℕ → ℝ → ℝ → ℝ) (K : ℝ) : Prop :=
  ∃ (U : W[n]) (f₀ g₀ : Y[false]) (f₁ g₁ : Y[true]), cirPairedFluxJetNorm hν hr n U ≤ K ∧
    G[false,n+1] U.val.1 f₀ g₀ ∧ G[true,n] U.val.2 f₁ g₁ ∧
    IsCIRPurePivotSource hν hr hT false (n+1) z b c f₀ ∧ IsCIRPurePivotSource hν hr hT true (n+1) z b c f₁ ∧
    IsCIRPurePivotSource hν hr hT false (n+1) p d e g₀ ∧ IsCIRPurePivotSource hν hr hT true (n+1) p d e g₁

/-- The factor contributions are the two fixed square-root norms. -/
noncomputable def cirPairedPureSourceBound (n : ℕ) (a Q C z p : ℝ) :=
  let D := |a| * (1+Q)
  let A := C + (2 : ℝ)^(n+1)*(C*Q)
  max (cirFirstOrderFibreBudget (n+1) |a| D (L[false]*z) +
         cirFirstOrderFibreBudget (n+1) C A (L[false]*p))
      (cirFirstOrderFibreBudget n |a| D (L[true]*z) + cirFirstOrderFibreBudget n C A (L[true]*p))

/-- The price and covariance expressions for two scalar inputs belong to the
source space of the inverse, including the extra derivative at light weight. -/
theorem cirScalar_priceCovarianceSource (n : ℕ)
    (a₀ : ℝ) (z p : cirScalarBochnerJetDomain hT (n+1))
    {q c : ℕ → ℝ → ℝ → ℝ} {Q C : ℝ}
    (hq : IsCIRBoundedPriceJet τ q (n+1) Q) (hc : IsCIRBoundedPriceJet τ c (n+2) C) :
    let a := cirNormalizedPriceFactor ν rate a₀
    HasCIRPairedPureSource hν hr hT n z p (cirConstantCoefficientJet a) (cirPriceSourceValueJet a q)
      c (cirCovarianceSourceValueJet c q)
      (cirPairedPureSourceBound hν hr n a Q C N[n+1,z] N[n+1,p]) := by
  intro a
  obtain ⟨f₀,f₁,hf,ef,ef'⟩ := exists_cirPurePivotSource hν hr hT n z
    (isCIRBoundedPriceJet_const τ (n+1) a) (isCIRBoundedPriceJet_priceValue a hq)
  obtain ⟨g₀,g₁,hg,eg,eg'⟩ := exists_cirPurePivotSource hν hr hT n p
    (hc.truncate (Nat.le_succ (n+1))) (isCIRBoundedPriceJet_covarianceValue hc hq)
  obtain ⟨U,hU,ex,ey⟩ := exists_cirPairedFluxJet_of_pivots hν hr n hf hg
  exact ⟨U,f₀,g₀,f₁,g₁,hU,ex,ey,ef,ef',eg,eg'⟩

end DufetelleMath.MathematicalFinance
