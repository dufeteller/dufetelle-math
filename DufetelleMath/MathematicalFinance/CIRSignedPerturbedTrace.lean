/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPerturbedStateTrace
import DufetelleMath.MathematicalFinance.CIRSignedPerturbedForward

/-! The signed realization provides its total-state witnesses on the light band. -/

open MeasureTheory Set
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

local notation "Z[" n "]" => cirScalarBochnerJetDomain hT.le (n+1)
local notation "B" => (ℕ → ℝ → ℝ → ℝ)
local notation "X[" n "]" => @cirPairedEnergyJet ν rate T hν hr hT.le ι₀ ι₁ n
local notation "Θ" => Icc (0 : ℝ) T

local notation "Mark[" n "]" => CIRWeakMarket T (n+1)
local notation "m₀" => (cirRelativeMarginalScalarMomentProfiles hν hr).1
local notation "m₁" => (cirRelativeFactorScalarMomentProfiles hν hr).1

local notation "Eval[" hs "," z "]" => fun t : Θ × ℝ => scalarPriceRepresentative hT.le hs z t.1 t.2
local notation "Law[" n "," p "," x "]" => cirPhysicalStateLaw hν hr hT n p x
local notation "Market[" n "," h "]" => @cirWeakMarketValue T (n+1) h

attribute [local instance] cirJointDirectionGroup cirJointDirectionSpace

local notation "Dir[" n "]" => (cirJointVarianceDirections T (n+1) : Type)
local notation "U[" n "]" => (cirFactorDirections T × Dir[n] × Dir[n])
local notation "Eqn" => (∀ j : ℤ, CIRPhysicalJetEquation ν rate (j : ℝ) T)
local notation "Signed[" n "]" => @IsCIRSignedPerturbedState ν rate T hν hr hT ι₀ ι₁ n

theorem IsCIRSignedPerturbedState.totalTrace (n : ℕ) (hs : 2 ≤ n+1)
    (a ξ : ℝ) (q c : B) (P : Eqn) (stationary : Bool) (R : ℝ) (p : ℝ → ℝ → ℝ)
    {Q C : ℝ}
    (hq : IsCIRBoundedPriceJet (volume.restrict (Ioc 0 T)) q (n+1) Q)
    (hc : IsCIRBoundedPriceJet (volume.restrict (Ioc 0 T)) c (n+2) C)
    (hrf : HasCIRMovingLightReference hν hr ξ ((0 : ℤ) : ℝ) a q c stationary p (P 0))
    (hp : IsCIRRegularReference ν rate T p)
    (h : Mark[n]) (u : U[n]) (x : X[n]) (w y : Z[n])
    (hw : Signed[n] hs a ξ q c P stationary R h u x w y)
    (hx : IsCIRNonnegativeState hν hr hT n x) :
    HasCIRPerturbedTotalTrace hν hr ξ hT a (c 0) p
      (fun z => scalarPriceRepresentative hT.le hs w z.1 z.2)
      (fun z => scalarPriceRepresentative hT.le hs y z.1 z.2) u
      (cirPhysicalStateLaw hν hr hT n p x) := by
  refine hw.elim fun m h₁ => h₁.elim fun k h₂ => h₂.elim fun _ h₃ => h₃.elim fun v h₄ =>
    h₄.elim fun r h₅ => h₅.elim fun f h₆ => h₆.elim fun center h₇ => h₇.elim fun pure h₈ =>
    h₈.elim fun product h₉ => h₉.elim fun rank h₁₀ => h₁₀.elim fun extra ho => ?_
  have hdata := ho.2.2.2
  have hsrc := hdata.2.2.2
  have hdef := cirSignedMarketCenter_ae hν hr hT n a q c 0 hs ξ hq hc stationary center hsrc.1
  have hrest := hsrc.2.2.2.2
  have hpair := cirPerturbedLightFluxDecomposition_ae hν hr hT n a q c 0 hs hq hc x m k v r w y
    f center pure product rank extra hdata.1 (fun t => ho.1 0 t 0) (fun t => ho.2.1 0 t 0)
    hrest.2.1 hsrc.2.1 hsrc.2.2.1 hsrc.2.2.2.1
  have hcor := cirTotalSourceCorrection_spatial hν hr hT n a q c hs ξ hq hc u w y x extra hrest.1 0
  exact IsCIRPhysicalStateSolution.perturbedTrace hν hr hT n a q c hs ξ p stationary P
    hq hc hrf hp.1 x w y u center f extra hrest.2.2 hx ⟨hdef,hpair,hcor⟩

end DufetelleMath.MathematicalFinance
