/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingSignedTrace
import DufetelleMath.MathematicalFinance.CIRMovingMarketFluxPath
import DufetelleMath.MathematicalFinance.CIRMovingMarketInterval

/-! Positivity for the additive-market coefficients, with no free choice of score or covariance. -/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
namespace DufetelleMath.MathematicalFinance
open DufetelleMath.Analysis

set_option backward.isDefEq.respectTransparency false
variable {ν rate T a₀ a₁ r B ξ b M ε : ℝ} (hν : 1 < ν) (hr : 0 < rate) (hT : 0 < T)
  [ι₀ : ∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i:ℝ) false)]
  [ι₁ : ∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i:ℝ) true)]
  {n : ℕ} (hs : 2 ≤ n+1)
  {a ρ : Icc (0:ℝ) T → ℝ → ℝ}
  (h : CIRMovingMarketData n a ρ a₀ a₁ r)
  (hb : CIRMovingMarketBounds a ρ b ν rate ξ B)
  (ht : T ≤ cirMovingCommonDuration hν hr a₀ a₁ r B ξ)
local notation "Θ" => Icc (0:ℝ) T
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "Jet[" f "]" => cirPointwiseCorrelationJet hT.le (f)
local notation "B₀" => fun t x => a t x / 2 * Real.sqrt (rate / ν)
local notation "B₁" => fun t x => cirMovingMarketDrift a b t x * Real.sqrt (rate / ν)
local notation "C₀" => cirMovingMarketTransport a ρ ν rate ξ
local notation "C₁" => cirMovingMarketCovarianceValue ρ a b ν rate ξ
local notation "q" => fun x => b * cirPriceBandScore 0 x
local notation "Eqn" => (∀ i : ℤ, CIRPhysicalJetEquation ν rate (i:ℝ) T)
local notation "R" => cirMovingPrincipalRadius hν hr a₀ a₁ r
local notation "α" => cirMovingInitialTilt (T:=T) hν hr a₀ a₁ r B ξ
variable (hα : ∀ t, cirMovingInitialTilt (T:=T) hν hr a₀ a₁ r B ξ t ≤ rate/4)
  {δ : ℝ} (hd : 0 < δ) (ha : ∀ t, δ ≤ cirMovingInitialTilt (T:=T) hν hr a₀ a₁ r B ξ t)
local notation "Eq[" j "]" => IsCIRMovingJetEquation hν hr j h.surface (h.drifts hb j) hT.le ht
local notation "Signed" => IsCIRMovingSignedState hν hr hT α hα hd ha n hs
  Jet[B₀] Jet[B₁] Jet[C₀] Jet[C₁]

/-- The actual market supplies both the covariance and the corrected
price score. The source and equation must use that very same market. -/
theorem cirMovingMarketSigned_nonneg (hξ : 0 < ξ)
    (htol : IsCIRMovingTolerance hν hr a₀ a₁ r B ξ ε)
    (hj : HasCIRMovingSourceJet hT.le τ ν rate ξ b a ρ n M)
    (E : Eqn) (j : ℤ) (he : Eq[j] (E j)) :
    HasCIRMovingSignedPositivity (a₀:=a₀) (a₁:=a₁) (r:=r) (B:=B) (ξ:=ξ)
      hν hr hT n j hs Jet[B₀] Jet[B₁] Jet[C₀] Jet[C₁] hα hd ha ε E := by
  have hc := CIRMovingMarketData.covariance hν hr h hb j
  have hq : Continuous (q) := (contDiff_cirPriceBandScore 0).continuous.const_mul b
  have hQ (x : ℝ) : |(q) x| ≤ |b| := by
    change |b * cirPriceBandScore 0 x| ≤ _
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (norm_cirPriceBandScore_le 0 x)
  have he' := cirMovingMarket_fluxPath hT.le h hb hj j
  exact cirMovingSignedState_nonneg hν hr hT n j h.surface (h.drifts hb j) ht hs (q)
    Jet[B₀] Jet[B₁] Jet[C₀] Jet[C₁] hα hd ha hc hq (fun _ _ => rfl) hQ hξ htol E he he'

end DufetelleMath.MathematicalFinance
