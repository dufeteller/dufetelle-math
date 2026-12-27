/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRSignedStatePositivity

/-! All fixed points on the market branch have nonnegative total pivot traces. -/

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

/-- Both pivot traces, at every time and every integer band. -/
def IsCIRNonnegativeState (x : X) : Prop :=
  ∀ (t : Θ) (i : ℤ),
    (∀ᵐ z ∂cirEnergyMeasure ν rate (i : ℝ) false,
      0 ≤ 1 + (cirEnergyJetCoord hν hr hT.le false (n+1) 0 i x.val.1).val.1 t z) ∧
    (∀ᵐ z ∂cirEnergyMeasure ν rate (i : ℝ) true,
      0 ≤ 1 + (cirEnergyJetCoord hν hr hT.le true n 0 i x.val.2).val.1 t z)

/-- Join the moment, center, flux and solution witnesses of one and the
same market state before transporting the resulting sign. -/
theorem HasCIRSignedWitnesses.nonneg (hs : 2 ≤ n+1) (ξ : ℝ) {Q C κ β ε : ℝ}
    (stationary : Bool) (R : Eqn)
    (hq : IsCIRBoundedPriceJet τ q (n+1) Q) (hc : IsCIRBoundedPriceJet τ c (n+2) C)
    (hκ : 0 < κ) (hβ : 0 ≤ β)
    (hrf : HasCIRLightReference hν hr ξ ((0 : ℤ) : ℝ) a q c κ β stationary (R 0))
    (he : 0 < ε) (htol : IsCIRLightTolerance hν hr ξ ((0 : ℤ) : ℝ) a Q C κ ε)
    (h : Mark) (x : X) (hw : HasCIRSignedWitnesses hν hr hT n hs (cirConstantCoefficientJet A) D c E R stationary
      (cirIncrementJetTolerance ε) h x) :
    IsCIRNonnegativeState hν hr hT n x := by
  refine hw.elim fun m h₁ => h₁.elim fun k h₂ => h₂.elim fun v h₃ => h₃.elim fun r h₄ =>
    h₄.elim fun w h₅ => h₅.elim fun y h₆ => h₆.elim fun f h₇ => h₇.elim fun center h₈ =>
    h₈.elim fun pure h₉ => h₉.elim fun product h₁₀ => h₁₀.elim fun rank ho => ?_
  have heq := ho.2.2
  have hi := heq.2
  have hf := hi.2.2
  have hdef := cirSignedMarketCenter_ae hν hr hT n a q c 0 hs ξ hq hc stationary center hf.1
  have hsrc := hf.2
  have hpair := cirLightFluxDecomposition_ae hν hr hT n a q c 0 hs hq hc x m k v r w y f center
    pure product rank heq.1 (fun t => ho.1 0 t 0) (fun t => ho.2.1 0 t 0)
    hsrc.2.2.2.1 hsrc.1 hsrc.2.1 hsrc.2.2.1
  have ht := IsCIRPhysicalStateSolution.nonneg_of_signed hν hr hT n a q c 0 hs ξ stationary R
    hq hc hκ hβ hrf he htol x w y center f hsrc.2.2.2.2 hi.1 hdef hpair
  exact fun t i => cirPairedEnergyJet_nonneg_one_add_pivot hν hr hT.le n x t (ht t) i

end DufetelleMath.MathematicalFinance
