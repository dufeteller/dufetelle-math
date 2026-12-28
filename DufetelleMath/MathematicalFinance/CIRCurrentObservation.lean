/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRProductPointwise
import DufetelleMath.MathematicalFinance.CIRLocalDivergenceValues

/-! Joint current representatives of the pure and state-dependent source operators. -/

open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (hT : 0 ≤ T)
  [ι₀ : ∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) false)]
  [ι₁ : ∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) true)]
  (n : ℕ) (a : ℝ) (q c : ℕ → ℝ → ℝ → ℝ)

local notation "τ" => volume.restrict (Ioc 0 T)
local notation "Z" => cirScalarBochnerJetDomain hT (n+1)
local notation "X" => @cirPairedEnergyJet ν rate T hν hr hT ι₀ ι₁ n
local notation "J" => @cirPairedFluxJet ν rate T hν hr ι₀ ι₁ n
local notation "R" => @IsCIRPairedProductSource ν rate T hν hr hT ι₀ ι₁ n
local notation "P" => @IsCIRPairedPureSource ν rate T hν hr hT ι₀ ι₁ n
local notation "A" => cirNormalizedPriceFactor ν rate a
local notation "B" => cirConstantCoefficientJet A
local notation "D" => cirPriceSourceValueJet A q
local notation "E" => cirCovarianceSourceValueJet c q
local notation "W[" z "," j "," i "," t "]" => cirScalarBochnerJet hT (n+1) z j i t
local notation "F[" U "," j "]" => cirFluxJetCoord hν hr false (n+1) (U).val.1 0 j
local notation "G[" x "," j "]" => (cirEnergyJetCoord hν hr hT false (n+1) 0 j (x).val.1).val.2

theorem IsCIRPairedPureSource.current_ae (w p : Z) (f : J)
    (h : P w p B D c E f) (j : ℤ) :
    ∀ᵐ t ∂τ, IsCIRPureCurrent (ν := ν) (rate := rate) (j : ℝ) a (q 0 t) (c 0 t) (E 0 t)
      W[w,j,0,t] W[w,j,1,t] W[p,j,0,t] W[p,j,1,t] (F[f,j] t) :=
  h.light_pointwise_ae j

theorem IsCIRPairedProductSource.current_ae {Q C : ℝ}
    (hq : IsCIRBoundedPriceJet τ q (n+1) Q) (hc : IsCIRBoundedPriceJet τ c (n+2) C)
    (w p : Z) (x : X) (f : J) (h : R w p x B D c E f) (j : ℤ) :
    ∀ᵐ t ∂τ, IsCIRProductCurrent (ν := ν) (rate := rate) (j : ℝ) a (q 0 t) (c 0 t) (E 0 t)
      W[w,j,0,t] W[w,j,1,t] W[p,j,0,t] W[p,j,1,t] (G[x,j] t) (F[f,j] t) := by
  obtain ⟨hb,hd,hc',he⟩ := measurable_cirPriceCovarianceSource A hq hc
  exact h.light_ae hb hd hc' he j

end DufetelleMath.MathematicalFinance
