/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingSourceBranch
import DufetelleMath.MathematicalFinance.CIRMovingMarketFlux
import DufetelleMath.MathematicalFinance.CIRMovingBranchRadius

/-! The physical relative branch for a moving market with the reference current at the algebra unit. -/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
namespace DufetelleMath.MathematicalFinance
open DufetelleMath.Analysis

set_option backward.isDefEq.respectTransparency false
variable {ν rate T a₀ a₁ r B ξ : ℝ} (hν : 1 < ν) (hr : 0 < rate)
  (s : CIRMovingSurfaceAt a₀ a₁ r)
local notation "Θ" => Icc (0:ℝ) T
local notation "T₀" => cirMovingCommonDuration hν hr a₀ a₁ r B ξ
local notation "α" => cirMovingInitialTilt (T := T) hν hr a₀ a₁ r B ξ

variable (hT : 0 < T) (ht : T ≤ cirMovingCommonDuration hν hr a₀ a₁ r B ξ)
  [∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) false)]
  [∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) true)]
  {n : ℕ} {a ρ : Icc (0:ℝ) T → ℝ → ℝ} {M b : ℝ}
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "Jet[" f "]" => cirPointwiseCorrelationJet hT.le (f)
local notation "hα" => cirMovingInitialTilt_upper hν hr s ht
local notation "hδ" => cirMovingInitialTilt_pos hν hr s
local notation "ha" => cirMovingInitialTilt_lower hν hr s ht

local notation "Eqn" => (∀ j : ℤ, CIRPhysicalJetEquation ν rate (j:ℝ) T)

/-- Local analytic solution for the relative parameter in the scalar jet space. -/
def HasCIRMovingMarketBranch (hs : 2 ≤ n+1) (a ρ : Θ → ℝ → ℝ) (b M : ℝ)
    (P : Eqn) (H R d : ℝ) : Prop :=
  HasCIRMovingSourceBranch hν hr hT α hα hδ ha n hs
    (Jet[fun t x => a t x / 2 * Real.sqrt (rate/ν)])
    (Jet[fun t x => cirMovingMarketDrift a b t x * Real.sqrt (rate/ν)])
    (Jet[cirMovingMarketTransport a ρ ν rate ξ])
    (Jet[cirMovingMarketCovarianceValue ρ a b ν rate ξ])
    (cirMovingPureSourceBudget hν hr n M) (cirPairedPhysicalSourceBudget ν rate n M 0 M)
    P H R d

theorem cirMovingMarketBranch (hn : 2 ≤ n) (hs : 2 ≤ n+1)
    (h : HasCIRMovingSourceJet hT.le τ ν rate ξ b a ρ n M)
    (P : Eqn) {H R d ε : ℝ} (hH : 0 ≤ H)
    (hrad : IsCIRMovingBranchRadius hν hr n M H R d ε)
    (hsol : HasCIRStateSolutionMap hν hr hT.le n P H)
    (hsmall : H * (cirMovingCenterBudget hν hr n M * Real.sqrt T) ≤ ε) :
    HasCIRMovingMarketBranch hν hr s hT ht hs a ρ b M P H R d := by
  refine hasCIRMovingSourceBranch_of_expansion hν hr hT α hα hδ ha n hs
    (Jet[fun t x => a t x / 2 * Real.sqrt (rate/ν)])
    (Jet[fun t x => cirMovingMarketDrift a b t x * Real.sqrt (rate/ν)])
    (Jet[cirMovingMarketTransport a ρ ν rate ξ])
    (Jet[cirMovingMarketCovarianceValue ρ a b ν rate ξ])
    (cirMovingPureSourceBudget hν hr n M) (cirPairedPhysicalSourceBudget ν rate n M 0 M)
    P H R d ε hrad (cirMovingMarketFlux hν hr s hT ht hn hs h) hsol ?_
  intro y hy
  have hz := cirScalarPriceTimeAlgebra_one_center hT n hs
  have H' := hz.norm_movingPureSource_le hν hr n h.price h.drift h.transport h.covariance hy
  exact (mul_le_mul_of_nonneg_left H' hH).trans hsmall

end DufetelleMath.MathematicalFinance
