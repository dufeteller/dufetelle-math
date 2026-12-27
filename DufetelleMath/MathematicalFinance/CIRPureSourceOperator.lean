/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPurePairedCombination
import DufetelleMath.MathematicalFinance.CIRPairedSourceBudget
import DufetelleMath.MathematicalFinance.CIRScalarPairSource
import DufetelleMath.MathematicalFinance.CIRReferenceSources

/-! The normalized pure price and covariance channels form a single bounded linear map. -/

open MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (hT : 0 < T)
  [ι₀ : ∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) false)]
  [ι₁ : ∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) true)]

local notation "Z[" n "]" => cirScalarBochnerJetDomain hT.le (n+1)
local notation "J[" n "]" => @cirPairedFluxJet ν rate T hν hr ι₀ ι₁ n
local notation "B" => (ℕ → ℝ → ℝ → ℝ)
local notation "N[" n "," z "]" => cirScalarTimeJetNorm (s := n+1) hT.le z
local notation "F[" n "]" => @cirPairedFluxJetNorm ν rate T hν hr ι₀ ι₁ n
local notation "R[" n "]" => @IsCIRPairedPureSource ν rate T hν hr hT.le ι₀ ι₁ n
local notation "H[" n "]" => @HasCIRPairedPureSource ν rate T hν hr hT.le ι₀ ι₁ n
local notation "G[" n "]" => cirScalarMomentStructure hT n
local notation "D[" n "]" => @cirPhysicalInputStructure ν rate T hν hr ι₀ ι₁ n

private def pureRelation (n : ℕ) (b c d e : B) (z p : Z[n]) (U : J[n]) :=
  R[n] z p b c d e U

/-- Linear realization, including every derivative of both fluxes at both weights. -/
def HasCIRPureSourceOperator (n : ℕ) (b c d e : B) (K : ℝ) : Prop :=
  HasBoundedScalarPairSource G[n] D[n] (pureRelation hν hr hT n b c d e) K

private theorem pureSourceEstimate (n : ℕ) (a Q C : ℝ) (b c d e : B)
    (h : ∀ z p : Z[n], H[n] z p b c d e (cirPairedPureSourceBound hν hr n a Q C N[n,z] N[n,p]))
    (z p : Z[n]) : ∃ U : J[n], pureRelation hν hr hT n b c d e z p U ∧
        F[n] U ≤ cirPairedPureSourceBudget hν hr n a Q C * max N[n,z] N[n,p] := by
  obtain ⟨U,hu,hU⟩ := (h z p).exists_bounded
  exact ⟨U,hu,hU.trans (cirPairedPureSourceBound_le hν hr n a Q C
    ((norm_nonneg _).trans (norm_cirScalarBochnerJet_le hT.le (n+1) z 0 0 (Nat.zero_le _)))
    ((norm_nonneg _).trans (norm_cirScalarBochnerJet_le hT.le (n+1) p 0 0 (Nat.zero_le _))))⟩

/-- Recover the operator on the product of the two uniform scalar jet spaces. -/
theorem hasCIRPureSourceOperator_of_bound (n : ℕ) (a Q C : ℝ) (b c d e : B)
    (h : ∀ z p : Z[n], H[n] z p b c d e (cirPairedPureSourceBound hν hr n a Q C N[n,z] N[n,p])) :
    HasCIRPureSourceOperator hν hr hT n b c d e (cirPairedPureSourceBudget hν hr n a Q C) :=
  hasBoundedScalarPairSource_of_combination G[n] D[n] (pureRelation hν hr hT n b c d e)
    (cirPairedPureSourceBudget hν hr n a Q C) (cirPairedPureSourceBudget_nonneg hν hr n a Q C)
    (pureSourceEstimate hν hr hT n a Q C b c d e h)
    (fun {_ _ _ _ _ _ _} hu hv a r hw => IsCIRPairedPureSource.linearCombination_eq hu hv a r hw)

/-- The same coefficient budgets that work on all initial intervals bound the
pure operator for either reference. -/
theorem HasCIRReferenceSources.linearPure (n : ℕ) (a₀ : ℝ) (q c : B) (Q C : ℝ)
    (h : HasCIRReferenceSources hν hr hT.le n a₀ q c Q C) :
    let a := cirNormalizedPriceFactor ν rate a₀
    HasCIRPureSourceOperator hν hr hT n (cirConstantCoefficientJet a) (cirPriceSourceValueJet a q)
      c (cirCovarianceSourceValueJet c q) (cirPairedPureSourceBudget hν hr n a Q C) :=
  hasCIRPureSourceOperator_of_bound hν hr hT n (cirNormalizedPriceFactor ν rate a₀) Q C
    _ _ _ _ h.2

end DufetelleMath.MathematicalFinance
