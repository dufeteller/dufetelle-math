/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRCurrentObservation

/-! The two increment sources on the complete density. -/

open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

attribute [local instance] cirUniformRankedHeavyGraphGroup cirUniformRankedHeavyGraphSpace

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (hT : 0 < T)
  [ι₀ : ∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) false)]
  [ι₁ : ∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) true)]
  (n : ℕ) (a : ℝ) (q c : ℕ → ℝ → ℝ → ℝ) (j : ℤ)

local notation "τ" => volume.restrict (Ioc 0 T)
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
local notation "V" => (cirClosedEnergyGraph ν rate μ : Type)
local notation "S[" i "]" => cirClosedEnergyGraph_component ν rate μ i
local notation "R" => @IsCIRPairedProductSource ν rate T hν hr hT.le ι₀ ι₁ n

/-- Adding the pure and state-dependent sources gives the increment
acting on the total state, for every realization of the four classes. -/
theorem cirIncrementSources_eq_pair_ae {Q C : ℝ}
    (hq : IsCIRBoundedPriceJet τ q (n+1) Q) (hc : IsCIRBoundedPriceJet τ c (n+2) C)
    (w p : Z) (x : X) (f g : J)
    (hf : P w p (cirConstantCoefficientJet A) D c E f)
    (hg : R w p x (cirConstantCoefficientJet A) D c E g) :
    ∀ᵐ t ∂τ, ∀ U : V, (∀ᵐ z ∂μ, S[0] U z = 1) → S[1] U = 0 →
      ∀ b e k l : B, IsCIRCurrentIncrement (ν := ν) (rate := rate) (j : ℝ) a
        (q 0 t) (c 0 t) (E 0 t) W[w,0,t] W[w,1,t] W[p,0,t] W[p,1,t] b e k l →
      F[f] t + F[g] t = cirLocalDivergencePair hν hr (j : ℝ) b e k l (U+G[x] t) := by
  have h₀ := IsCIRPairedPureSource.current_ae hν hr hT.le n a q c w p f hf j
  have h₁ := IsCIRPairedProductSource.current_ae hν hr hT.le n a q c hq hc w p x g hg j
  filter_upwards [h₀,h₁] with t hs ht U hu hv b e k l hi
  have hh := IsCIRPureCurrent.on_one (j : ℝ) hs hu hv
  have hr' := IsCIRProductCurrent.add (j : ℝ) hh ht
  exact IsCIRProductCurrent.eq_pair hν hr (j : ℝ) hr' hi

end DufetelleMath.MathematicalFinance
