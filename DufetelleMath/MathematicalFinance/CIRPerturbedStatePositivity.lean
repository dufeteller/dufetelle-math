/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPerturbedLightPositivity
import DufetelleMath.MathematicalFinance.CIRSignedMarketCenter
import DufetelleMath.MathematicalFinance.CIRLightStateObservation
import DufetelleMath.MathematicalFinance.CIRPivotTransfer

/-! Positivity of a perturbed state via its light equation and continuous traces. -/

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

local notation "Eqn" => (∀ i : ℤ, CIRPhysicalJetEquation ν rate (i : ℝ) T)
local notation "U" => @IsCIRPhysicalStateSolution ν rate T hν hr hT.le ι₀ ι₁ n
local notation "L[" x "]" => cirEnergyJetCoord hν hr hT.le false (n+1) 0 j (x).val.1
local notation "Mark" => CIRWeakMarket T (n+1)
local notation "Graph" => cirEnergyJetGraph (ν := ν) (rate := rate) hT.le false j
local notation "Zero" => cirJetZeroGraph (T := T) (ν := ν) (rate := rate) false j
local notation "Tr" => cirJetTrace (ν := ν) (rate := rate) hT.le false j

local notation "V" => (cirClosedEnergyGraph ν rate μ : Type)
local notation "S[" i "]" => cirClosedEnergyGraph_component ν rate μ i

/-- Positivity at a single band from the light component of the physical
inverse. Both the graph coordinate and its continuous trace are transported. -/
theorem IsCIRPhysicalStateSolution.nonneg_of_perturbed (hs : 2 ≤ n+1) (ξ : ℝ) {Q C κ β ε δ : ℝ}
    (stationary : Bool) (R : Eqn)
    (hq : IsCIRBoundedPriceJet τ q (n+1) Q) (hc : IsCIRBoundedPriceJet τ c (n+2) C)
    (hκ : 0 < κ) (hβ : 0 ≤ β)
    (hrf : HasCIRLightReference hν hr ξ (j : ℝ) a q c κ β stationary (R j))
    (he : 0 < ε) (htol : IsCIRLightTolerance hν hr ξ (j : ℝ) a Q C κ ε)
    (ht : IsCIRExtraTolerance ν rate (cirLightProfileBudget a Q C) κ δ)
    (x : X) (w y : Z) (center f extra : J) (hsol : U R f x)
    (hsmall : IsCIRIncrementBound hT n w y (cirIncrementJetTolerance ε))
    (hdef : ∀ᵐ t ∂τ, IsCIRLightCenterAt hν hr ξ (j : ℝ) a (q 0 t) (c 0 t) stationary (F[center] t))
    (hpair : ∀ᵐ t ∂τ, IsCIRLightFluxDecomposition hν hr (j : ℝ) a (q 0 t) (c 0 t) (E 0 t)
      Rep[hs,w,t] Rep[hs,y,t] (G[x] t) (F[center] t) (F[f] t + F[extra] t))
    (hex : ∀ᵐ t ∂τ, ∀ U₀ : V, (∀ᵐ z ∂μ, S[0] U₀ z = 1) → S[1] U₀ = 0 → S[2] U₀ = 0 →
      HasCIRExtraFieldAt hν hr (j : ℝ) δ (U₀+G[x] t) (F[extra] t)) :
    ∀ t : Θ, ∀ᵐ z ∂μ, 0 ≤ 1 + (L[x]).val.1 t z := by
  have h₀ := IsCIRPhysicalStateSolution.light hν hr hT.le n R hsol j
  let g : Zero := h₀.choose
  have hx : L[x] = Tr g := h₀.choose_spec.1
  have h₁ := (congrArg (fun u : Graph => ∀ᵐ t ∂τ,
    IsCIRLightFluxDecomposition hν hr (j : ℝ) a (q 0 t) (c 0 t) (E 0 t) Rep[hs,w,t] Rep[hs,y,t]
      (u.val.2 t) (F[center] t) (F[f] t + F[extra] t)) hx).mp hpair
  have h₂ := (congrArg (fun u : Graph => ∀ᵐ t ∂τ, ∀ U₀ : V, (∀ᵐ z ∂μ, S[0] U₀ z = 1) →
    S[1] U₀ = 0 → S[2] U₀ = 0 →
    HasCIRExtraFieldAt hν hr (j : ℝ) δ (U₀+u.val.2 t) (F[extra] t)) hx).mp hex
  refine (congrArg (fun u : Graph => ∀ t : Θ, ∀ᵐ z ∂μ, 0 ≤ 1 + u.val.1 t z) hx).mpr ?_
  exact HasCIRLightReference.perturbed_nonneg hν hr ξ (j : ℝ) hT n a q c stationary (R j) hq hc hκ hβ hrf he htol ht
    (fun t => Rep[hs,w,t]) (fun t => Rep[hs,y,t]) g F[center] F[f] F[extra] h₀.choose_spec.2
    (fun t => contDiff_scalarPriceRepresentative hT.le hs w (clampTimeInterval hT.le t))
    (fun t => contDiff_scalarPriceRepresentative hT.le hs y (clampTimeInterval hT.le t))
    (fun t => scalarPriceRepresentative_pair_of_tolerance hT.le hs w y (ε := ε) hsmall (clampTimeInterval hT.le t))
    hdef h₁ h₂

end DufetelleMath.MathematicalFinance
