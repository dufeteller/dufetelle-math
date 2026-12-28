/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRFreezeReference
import DufetelleMath.MathematicalFinance.CIRStationaryCenterEquation
import DufetelleMath.MathematicalFinance.CIRSignedWitnesses

/-! Center identities for the actual paired source on the light band. -/

open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open BanachLSV

attribute [local instance] cirUniformRankedHeavyGraphGroup cirUniformRankedHeavyGraphSpace

open DufetelleMath.Analysis

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (hT : 0 < T)
  [ι₀ : ∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) false)]
  [ι₁ : ∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) true)]
  (n : ℕ) (a : ℝ) (q c : ℕ → ℝ → ℝ → ℝ) (j : ℤ)

local notation "τ" => volume.restrict (Ioc 0 T)
local notation "Θ" => Icc (0 : ℝ) T
local notation "μ" => cirEnergyMeasure ν rate (j : ℝ) false
local notation "B" => (Lp ℝ ⊤ μ : Type)
local notation "Z" => cirScalarBochnerJetDomain hT.le (n+1)
local notation "X" => @cirPairedEnergyJet ν rate T hν hr hT.le ι₀ ι₁ n
local notation "J" => @cirPairedFluxJet ν rate T hν hr ι₀ ι₁ n
local notation "P" => @IsCIRPairedPureSource ν rate T hν hr hT.le ι₀ ι₁ n
local notation "A" => cirNormalizedPriceFactor ν rate a
local notation "D" => cirPriceSourceValueJet A q
local notation "E" => cirCovarianceSourceValueJet c q
local notation "W[" z "," i "," t "]" => cirScalarBochnerJet hT.le (n+1) z j i t
local notation "F[" U "]" => cirFluxJetCoord hν hr false (n+1) (U).val.1 0 j
local notation "G[" x "]" => (cirEnergyJetCoord hν hr hT.le false (n+1) 0 j (x).val.1).val.2
local notation "hp" => (cirRelativeMarginalScalarMomentProfiles hν hr).1
local notation "hk" => (cirRelativeFactorScalarMomentProfiles hν hr).1
local notation "ProdSrc" => @IsCIRPairedProductSource ν rate T hν hr hT.le ι₀ ι₁ n
local notation "Rep[" hs "," z "," t "]" =>
  scalarPriceRepresentative hT.le hs z (clampTimeInterval hT.le t)

local notation "Unit[" hs "]" => cirScalarAlgebraUnit hT n hs

private theorem zeroCenterFlux_light_ae (f : J) (hf : IsCIRZeroCenterFlux hν hr n f) :
    ∀ᵐ t ∂τ, F[f] t = 0 := by
  have hz : F[f] = 0 := congrArg (fun u : J => F[u]) hf
  rw [hz]
  exact Lp.coeFn_zero _ _ _

/-- The same center identity covers the stationary reference with its
pure input and the compensated reference with the zero pair. -/
theorem cirSignedMarketCenter_ae (hs : 2 ≤ n+1) (ξ : ℝ) {Q C : ℝ}
    (hq : IsCIRBoundedPriceJet τ q (n+1) Q) (hc : IsCIRBoundedPriceJet τ c (n+2) C)
    (stationary : Bool) (center : J)
    (h : if stationary then P Unit[hs] Unit[hs] (cirConstantCoefficientJet A) D c E center
      else IsCIRZeroCenterFlux hν hr n center) :
    ∀ᵐ t ∂τ, IsCIRLightCenterAt hν hr ξ (j : ℝ) a (q 0 t) (c 0 t) stationary (F[center] t) := by
  cases stationary
  · exact zeroCenterFlux_light_ae hν hr n j center h
  · have h₀ := cirStationaryCenterEquation_ae hν hr hT.le n a q c j hq hc
      Unit[hs] center h (cirScalarPriceTimeAlgebra_one_center hT n hs)
    exact h₀.mono fun _ ht => ht ξ

end DufetelleMath.MathematicalFinance
