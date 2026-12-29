/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingAdditiveBranch
import DufetelleMath.MathematicalFinance.CIRMovingMarketBranch

/-! The moving market branch for additive increments in the precise weak market space. -/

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

/-- Local analytic solution parametrized by additive weak increments of the variance surface. -/
def HasCIRMovingAdditiveMarket (hs : 2 ≤ n+1) (a ρ : Θ → ℝ → ℝ) (b M : ℝ)
    (P : Eqn) (H K R d ε : ℝ) : Prop :=
  HasCIRMovingAdditiveBranch hν hr hT α hα hδ ha n hs
    (Jet[fun t x => a t x / 2 * Real.sqrt (rate/ν)])
    (Jet[fun t x => cirMovingMarketDrift a b t x * Real.sqrt (rate/ν)])
    (Jet[cirMovingMarketTransport a ρ ν rate ξ])
    (Jet[cirMovingMarketCovarianceValue ρ a b ν rate ξ])
    (cirMovingPureSourceBudget hν hr n M) (cirPairedPhysicalSourceBudget ν rate n M 0 M)
    P H a K R d ε

theorem HasCIRMovingMarketBranch.additive (hs : 2 ≤ n+1)
    (P : Eqn) {H K R d ε : ℝ} (he : 0 < ε) (hd : K*ε < d)
    (hm : HasCIRMovingMarketEmbedding hT.le hs a K)
    (h : HasCIRMovingMarketBranch hν hr s hT ht hs a ρ b M P H R d) :
    HasCIRMovingAdditiveMarket hν hr s hT ht hs a ρ b M P H K R d ε :=
  HasCIRMovingSourceBranch.additive hν hr hT α hα hδ ha n hs
    (Jet[fun t x => a t x / 2 * Real.sqrt (rate/ν)])
    (Jet[fun t x => cirMovingMarketDrift a b t x * Real.sqrt (rate/ν)])
    (Jet[cirMovingMarketTransport a ρ ν rate ξ])
    (Jet[cirMovingMarketCovarianceValue ρ a b ν rate ξ])
    (cirMovingPureSourceBudget hν hr n M) (cirPairedPhysicalSourceBudget ν rate n M 0 M)
    P H a K R d ε he hd hm h

end DufetelleMath.MathematicalFinance
