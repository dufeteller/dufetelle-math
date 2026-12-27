/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRRemovePerturbedFlux
import DufetelleMath.MathematicalFinance.CIRLightFluxDecomposition

/-! Recover the original light flux identity after adding back the signed correction. -/

open Filter MeasureTheory Set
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

/-- The extra term can be separated before the horizontal and vertical
coefficient corrections are identified. -/
theorem cirPerturbedLightFluxDecomposition_ae (hs : 2 ≤ n+1) {Q C : ℝ}
    (hq : IsCIRBoundedPriceJet τ q (n+1) Q) (hc : IsCIRBoundedPriceJet τ c (n+2) C)
    (x : X) (p k v r w y : Z) (f center pure product rank extra : J)
    (her : IsCIRProjectedRankData hT n p k v r)
    (hM : ∀ t : Θ, cirScalarMomentRead hT n j t 0 p = cirPairedMomentTrace hν hr hT n hp j t 0 x)
    (hK : ∀ t : Θ, cirScalarMomentRead hT n j t 0 k = cirPairedMomentTrace hν hr hT n hk j t 0 x)
    (hsum : IsCIRPerturbedFluxSum hν hr n f center pure product rank extra)
    (hpure : P w y (cirConstantCoefficientJet A) D c E pure)
    (hproduct : ProdSrc w y x (cirConstantCoefficientJet A) D c E product)
    (hrank : P v r (cirConstantCoefficientJet A) D c E rank) :
    ∀ᵐ t ∂τ, IsCIRLightFluxDecomposition hν hr (j : ℝ) a (q 0 t) (c 0 t) (E 0 t)
      Rep[hs,w,t] Rep[hs,y,t] (G[x] t) (F[center] t) (F[f] t + F[extra] t) := by
  have H := cirLightFluxDecomposition_ae hν hr hT n a q c j hs hq hc x p k v r w y
    (cirSumInputs hν hr n f extra) center pure product rank her hM hK
    (IsCIRPerturbedFluxSum.remove hν hr n hsum) hpure hproduct hrank
  refine (H.and (cirSumInputs_light_ae hν hr n f extra j)).mono fun t ht => ?_
  exact ht.2 ▸ ht.1

end DufetelleMath.MathematicalFinance
