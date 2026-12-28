/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRStateForward
import DufetelleMath.MathematicalFinance.CIRCalibratedState

/-! Joint evolution and calibration with common scalar profiles. -/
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
  (n : ℕ) (a : ℝ) (q c : ℕ → ℝ → ℝ → ℝ)

local notation "τ" => volume.restrict (Ioc 0 T)
local notation "Θ" => Icc (0 : ℝ) T
local notation "Z" => cirScalarBochnerJetDomain hT.le (n+1)
local notation "X" => @cirPairedEnergyJet ν rate T hν hr hT.le ι₀ ι₁ n
local notation "A" => cirNormalizedPriceFactor ν rate a
local notation "D" => cirPriceSourceValueJet A q
local notation "E" => cirCovarianceSourceValueJet c q

local notation "Eqn" => (∀ i : ℤ, CIRPhysicalJetEquation ν rate (i : ℝ) T)
local notation "Mark" => CIRWeakMarket T (n+1)

/-- Time integrability, marginal projection, and the full joint weak
equation are properties of one probability curve with the same coefficients. -/
def HasCIRForwardState (hs : 2 ≤ n+1) (ξ : ℝ) (p : ℝ → ℝ → ℝ) (h : Mark) (x : X) : Prop :=
  HasCIRSpaceTimeLaw (cirPhysicalStateLaw hν hr hT n p x) ∧
  ∃ m k w y : Z, IsCIRCalibratedProfile hν hr hT n hs a ξ c p h x m k w y ∧
    IsCIRStateForwardEquation hν hr hT n a c hs ξ p x w y

theorem HasCIRSignedWitnesses.forward (hs : 2 ≤ n+1) (ξ : ℝ) {Q C : ℝ} (p : ℝ → ℝ → ℝ)
    (stationary : Bool) (R : Eqn)
    (hq : IsCIRBoundedPriceJet τ q (n+1) Q) (hc : IsCIRBoundedPriceJet τ c (n+2) C)
    (hrf : HasCIRMovingLightReference hν hr ξ ((0 : ℤ) : ℝ) a q c stationary p (R 0))
    (hp : IsCIRRegularReference ν rate T p)
    (hcov : Measurable (fun s : ℝ × ℝ => c 0 s.1 s.2) ∧ ∃ L : ℝ, 0 ≤ L ∧ ∀ t x, |c 0 t x| ≤ L)
    (tol : ℝ) (h : Mark) (x : X) (hw : HasCIRSignedWitnesses hν hr hT n hs (cirConstantCoefficientJet A) D c E R stationary
      tol h x)
    (hn : IsCIRNonnegativeState hν hr hT n x) (hl : IsCIRProbabilityState hν hr hT n p x) :
    HasCIRForwardState hν hr hT n a c hs ξ p h x := by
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
  have he := IsCIRPhysicalStateSolution.forward_of_signed hν hr hT n a q c hs ξ p stationary R
    hq hc hrf hp.1 x w y center f hsrc.2.2.2.2 hn hdef hpair
  have hcal := isCIRCalibratedProfile_of_moments hν hr hT n hs a ξ c p h x hp hcov hn hl
    m k w y ho.1 ho.2.1 hi.2.1
  exact ⟨hcal.1,m,k,w,y,hcal.2,he⟩

end DufetelleMath.MathematicalFinance
