/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingFluxExpansion
import DufetelleMath.MathematicalFinance.CIRMovingWeakSources

/-! The analytic flux expansion for a regular market on an initial interval. -/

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

include s in
theorem cirMovingInitialTilt_upper (ht : T ≤ T₀) (t : Θ) : α t ≤ rate/4 :=
  (cirMovingCommonTilt_range hν hr s t.2.1 (t.2.2.trans ht)).2.2.2

variable (hT : 0 < T) (ht : T ≤ cirMovingCommonDuration hν hr a₀ a₁ r B ξ)
  [∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) false)]
  [∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) true)]
  {n : ℕ} {a ρ : Icc (0:ℝ) T → ℝ → ℝ} {M b : ℝ}
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "Jet[" f "]" => cirPointwiseCorrelationJet hT.le (f)
local notation "hα" => cirMovingInitialTilt_upper hν hr s ht
local notation "hδ" => cirMovingInitialTilt_pos hν hr s
local notation "ha" => cirMovingInitialTilt_lower hν hr s ht

/-- The two original gamma observations and the two physical current operators,
with their analytic joint expansion in the paired weak flux space. -/
def HasCIRMovingMarketFlux (hs : 2 ≤ n+1) (a ρ : Θ → ℝ → ℝ) (b M : ℝ) : Prop :=
  HasCIRMovingFluxExpansion hν hr hT α hα hδ ha n hs
    (Jet[fun t x => a t x / 2 * Real.sqrt (rate/ν)])
    (Jet[fun t x => cirMovingMarketDrift a b t x * Real.sqrt (rate/ν)])
    (Jet[cirMovingMarketTransport a ρ ν rate ξ])
    (Jet[cirMovingMarketCovarianceValue ρ a b ν rate ξ])
    (cirMovingPureSourceBudget hν hr n M) (cirPairedPhysicalSourceBudget ν rate n M 0 M)

theorem cirMovingMarketFlux (hn : 2 ≤ n) (hs : 2 ≤ n+1)
    (h : HasCIRMovingSourceJet hT.le τ ν rate ξ b a ρ n M) :
    HasCIRMovingMarketFlux hν hr s hT ht hs a ρ b M := by
  have pureOp := cirMovingPureOperator hν hr hT α hα n h.price h.drift h.transport h.covariance
  have prodOp := cirMovingProductOperator hν hr hT n hn h.price h.drift h.transport h.covariance
  exact hasCIRMovingFluxExpansion_of_operators hν hr hT α hα hδ ha n hs
    _ _ _ _ _ _ pureOp prodOp

end DufetelleMath.MathematicalFinance
