/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingSignedPositivity

/-! Trace positivity from the physical moving equation, the matched coefficient paths and the uniform tolerance. -/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
namespace DufetelleMath.MathematicalFinance
open DufetelleMath.Analysis

open BanachLSV
set_option backward.isDefEq.respectTransparency false
attribute [local instance] cirUniformRankedHeavyGraphGroup cirUniformRankedHeavyGraphSpace
variable {ν rate T a₀ a₁ r B ξ : ℝ} (hν : 1 < ν) (hr : 0 < rate) (hT : 0 < T)
  [ι₀ : ∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) false)]
  [ι₁ : ∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) true)]
  (n : ℕ) (j : ℤ)
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "Θ" => Icc (0 : ℝ) T
local notation "π₀" => clampTimeInterval hT.le
local notation "μe" => cirEnergyMeasure ν rate (j:ℝ) false
local notation "V" => (cirClosedEnergyGraph ν rate μe : Type)
local notation "H" => (Lp ℝ 2 μe : Type)
local notation "Z" => cirScalarBochnerJetDomain hT.le (n+1)
local notation "X" => @cirPairedEnergyJet ν rate T hν hr hT.le ι₀ ι₁ n
local notation "J" => @cirPairedFluxJet ν rate T hν hr ι₀ ι₁ n
local notation "W[" z "," i "," t "]" => cirScalarBochnerJet hT.le (n+1) z j i t
local notation "F[" z "," t "]" => cirFluxJetCoord hν hr false (n+1) (z).val.1 0 j t
local notation "G[" x "]" => cirEnergyJetCoord hν hr hT.le false (n+1) 0 j (x).val.1
local notation "U[" x "," t "]" => (G[x]).val.2 t
local notation "Rep[" hs "," z "," t "]" => scalarPriceRepresentative hT.le hs z (π₀ t)
local notation "ProdSrc" => @IsCIRPairedProductSource ν rate T hν hr hT.le ι₀ ι₁ n

variable (s : Icc (0:ℝ) T → CIRMovingSurfaceAt a₀ a₁ r)
  (d : Icc (0:ℝ) T → CIRMovingDriftAt B) (hT' : T ≤ cirMovingCommonDuration hν hr a₀ a₁ r B ξ)
  (hs : 2 ≤ n+1) (q : ℝ → ℝ)
local notation "Eqn" => (∀ i : ℤ, CIRPhysicalJetEquation ν rate (i:ℝ) T)
local notation "Sol" => @IsCIRPhysicalStateSolution ν rate T hν hr hT.le ι₀ ι₁ n
local notation "F₀[" f "]" => cirFluxJetCoord hν hr false (n+1) (f).val.1 0 j
local notation "In" => IsCIRMovingResolvedInput hν hr j s d hT hT' hs q
local notation "Pos" => IsCIRMovingGraphPositive (a₀:=a₀) (a₁:=a₁) (r:=r)
  (B:=B) (ξ:=ξ) hν hr j hT.le
local notation "R" => cirMovingPrincipalRadius hν hr a₀ a₁ r
local notation "L" => cirMovingCommonSpeed hν hr a₀ a₁ r B ξ

local notation "α" => cirMovingInitialTilt (T:=T) hν hr a₀ a₁ r B ξ
variable (b c k l : ℕ → ℝ → ℝ → ℝ)
  (hα : ∀ t, cirMovingInitialTilt (T:=T) hν hr a₀ a₁ r B ξ t ≤ rate/4)
  {δ : ℝ} (hd : 0 < δ) (ha : ∀ t, δ ≤ cirMovingInitialTilt (T:=T) hν hr a₀ a₁ r B ξ t)
local notation "P" => @IsCIRMovingPairedPureSource ν rate T hν hr hT.le ι₀ ι₁ n α hα
local notation "hp" => (cirRelativeMarginalScalarMomentProfiles hν hr).1
local notation "hk" => (cirRelativeFactorScalarMomentProfiles hν hr).1
local notation "Read[" h "]" => cirMovingPairedRead hT hν hr n (cirMovingGammaPath α hd ha h) j
local notation "Unit₀" => cirScalarAlgebraUnit hT n hs
local notation "Path" => HasCIRMovingFluxPath hT.le ν rate s d q b c k l
local notation "Signed" => IsCIRMovingSignedState hν hr hT α hα hd ha n hs b c k l

theorem cirMovingSignedState_nonneg {Q ε : ℝ} (hc : HasCIRMovingCovariance s d ν rate ξ)
    (hq : Continuous q) (hl : ∀ t x, (d t).score x = cirPriceBandScore (j:ℝ) x - q x)
    (hQ : ∀ x, |q x| ≤ Q) (hξ : 0 < ξ) (htol : IsCIRMovingTolerance hν hr a₀ a₁ r B ξ ε)
    (E : Eqn) (h : IsCIRMovingJetEquation hν hr j s d hT.le hT' (E j)) (he : Path) :
    HasCIRMovingSignedPositivity hν hr hT n j hs b c k l hα hd ha ε E := by
  have hc' := cirMovingSignedInput hν hr hT n j s d hT' hs q b c k l hα hd ha he
  have hn := cirMovingState_nonneg hν hr hT n j s d hT' hs q hc hq hl hQ hξ htol E h
  exact cirMovingSigned_nonneg_of_input hν hr hT n j s d hT' hs q b c k l hα hd ha E hc' hn

end DufetelleMath.MathematicalFinance
