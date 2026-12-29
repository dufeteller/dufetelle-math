/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingPairedCombination
import DufetelleMath.MathematicalFinance.CIRMovingPureBudget
import DufetelleMath.MathematicalFinance.CIRPureSourceOperator

/-! The moving pure price and covariance channels form a single bounded linear map. -/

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

variable (α : C(Icc (0:ℝ) T,ℝ)) (hα : ∀ t, α t ≤ rate/4)

local notation "Z[" n "]" => cirScalarBochnerJetDomain hT.le (n+1)
local notation "J[" n "]" => @cirPairedFluxJet ν rate T hν hr ι₀ ι₁ n
local notation "B" => (ℕ → ℝ → ℝ → ℝ)
local notation "N[" n "," z "]" => cirScalarTimeJetNorm (s := n+1) hT.le z
local notation "F[" n "]" => @cirPairedFluxJetNorm ν rate T hν hr ι₀ ι₁ n
local notation "R[" n "]" => @IsCIRMovingPairedPureSource ν rate T hν hr hT.le ι₀ ι₁ n α hα
local notation "H[" n "]" => @HasCIRMovingPureEstimate ν rate T hν hr hT.le ι₀ ι₁ α hα n
local notation "G[" n "]" => cirScalarMomentStructure hT n
local notation "D[" n "]" => @cirPhysicalInputStructure ν rate T hν hr ι₀ ι₁ n

private def movingPureRelation (n : ℕ) (b c d e : B) (z p : Z[n]) (U : J[n]) :=
  R[n] z p b c d e U

/-- Linear realization, including every derivative of both fluxes at both weights. -/
def HasCIRMovingPureOperator (n : ℕ) (b c d e : B) (K : ℝ) : Prop :=
  HasBoundedScalarPairSource G[n] D[n] (movingPureRelation hν hr hT α hα n b c d e) K

private theorem movingPureEstimate (n : ℕ) (M : ℝ) (hM : 0 ≤ M) (b c d e : B)
    (h : ∀ z p : Z[n], H[n] z p b c d e M)
    (z p : Z[n]) : ∃ U : J[n], movingPureRelation hν hr hT α hα n b c d e z p U ∧
        F[n] U ≤ cirMovingPureSourceBudget hν hr n M * max N[n,z] N[n,p] := by
  obtain ⟨U,hu,hU⟩ := HasCIRMovingPairedPureSource.exists_bounded (h z p)
  exact ⟨U,hu,hU.trans (cirMovingPureSourceBound_le hν hr n hM
    ((norm_nonneg _).trans (norm_cirScalarBochnerJet_le hT.le (n+1) z 0 0 (Nat.zero_le _)))
    ((norm_nonneg _).trans (norm_cirScalarBochnerJet_le hT.le (n+1) p 0 0 (Nat.zero_le _))))⟩

/-- Recover the operator on the product of the two uniform scalar jet spaces. -/
theorem hasCIRMovingPureOperator_of_bound (n : ℕ) (M : ℝ) (hM : 0 ≤ M) (b c d e : B)
    (h : ∀ z p : Z[n], H[n] z p b c d e M) :
    HasCIRMovingPureOperator hν hr hT α hα n b c d e (cirMovingPureSourceBudget hν hr n M) :=
  hasBoundedScalarPairSource_of_combination G[n] D[n] (movingPureRelation hν hr hT α hα n b c d e)
    (cirMovingPureSourceBudget hν hr n M) (cirMovingPureSourceBudget_nonneg hν hr n M)
    (movingPureEstimate hν hr hT α hα n M hM b c d e h)
    (fun {_ _ _ _ _ _ _} hu hv a r hw => IsCIRMovingPairedPureSource.linearCombination_eq hu hv a r hw)

theorem cirMovingPureOperator (n : ℕ) {b c d e : B} {M : ℝ}
    (hb : IsCIRBoundedPriceJet (volume.restrict (Ioc 0 T)) b (n+1) M)
    (hc : IsCIRBoundedPriceJet (volume.restrict (Ioc 0 T)) c (n+1) M)
    (hd : IsCIRBoundedPriceJet (volume.restrict (Ioc 0 T)) d (n+1) M)
    (he : IsCIRBoundedPriceJet (volume.restrict (Ioc 0 T)) e (n+1) M) :
    HasCIRMovingPureOperator hν hr hT α hα n b c d e (cirMovingPureSourceBudget hν hr n M) :=
  hasCIRMovingPureOperator_of_bound hν hr hT α hα n M hb.nonneg b c d e
    (fun z p => cirMovingPairedPureSource hν hr hT.le α hα n z p hb.nonneg hb hc hd he)

end DufetelleMath.MathematicalFinance
