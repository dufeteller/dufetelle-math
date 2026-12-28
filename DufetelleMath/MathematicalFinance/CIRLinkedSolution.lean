/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRLinkedJoint
import DufetelleMath.MathematicalFinance.CIRLinkedFrozen
import DufetelleMath.MathematicalFinance.CIRIncrementToInterior

/-! Locally unique solution of the market equation and calibrated diffusion on one horizon. -/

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

variable {ν rate T T₀ : ℝ} (hν : 1 < ν) (hr : 0 < rate) (hT : 0 < T)
  [ι₀ : ∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) false)]
  [ι₁ : ∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) true)]
  (n : ℕ) (a : ℝ) (q c : ℕ → ℝ → ℝ → ℝ)

local notation "Θ" => Icc (0 : ℝ) T
local notation "X" => @cirPairedEnergyJet ν rate T hν hr hT.le ι₀ ι₁ n
local notation "A" => cirNormalizedPriceFactor ν rate a
local notation "D" => cirPriceSourceValueJet A q
local notation "E" => cirCovarianceSourceValueJet c q

local notation "Eqn" => (∀ i : ℤ, CIRPhysicalJetEquation ν rate (i : ℝ) T)
local notation "Mark" => CIRWeakMarket T (n+1)

local notation "Pure" => cirPairedPureSourceBudget hν hr n A
local notation "ProdBound" => cirPairedPhysicalSourceBudget ν rate n A
local notation "B₀" => cirConstantCoefficientJet A

local notation "I" => Icc (0 : ℝ) T₀
local notation "j₀" => ((0 : ℤ) : ℝ)

local notation "score" => (fun t : I => q 0 t.val)
local notation "cov" => (fun t : I => c 0 t.val)

/-- Transfer all state observations to the frozen path law, retaining the
local uniqueness conclusion and the state and market radii. -/
theorem HasCIRLinkedState.frozen (hs : 2 ≤ n+1) (Q C : ℝ) (R : Eqn) (H : ℝ)
    (stationary : Bool) (r d ε : ℝ) (p : ℝ → ℝ → ℝ) (ξ : ℝ) (b : I → ℝ → ℝ)
    (incl : Θ → I) {U V M N L k β η : ℝ}
    (hi : Measurable incl) (hk : 0 < k) (hβ : 0 ≤ β)
    (href : HasCIRFrozenBand hν hr ξ j₀ a score cov b M N L k β)
    (htol : IsCIRLightTolerance hν hr ξ j₀ a M N k η)
    (hq : IsCIRBoundedPriceJet (volume.restrict (Ioc 0 T)) q (n+1) U)
    (hc : IsCIRBoundedPriceJet (volume.restrict (Ioc 0 T)) c (n+2) V)
    (hrf : HasCIRMovingLightReference hν hr ξ j₀ a q c stationary p (R 0))
    (hp : IsCIRRegularReference ν rate T p)
    (hpos : ∀ t ∈ Ioo 0 T, ∀ z, 0 < p t z)
    (hincl : ∀ t, (incl t).val = t.val)
    (hprice : HasCIRPricingReference ν rate p score cov b incl)
    (hcb : IsCIRBoundedSlice (fun z : Θ × ℝ => c 0 (incl z.1).val z.2))
    (ha : 0 < a) (hξ : 0 < ξ)
    (hρ : ∃ ρ, IsCIRReferenceCorrelation hT ν rate ξ a cov incl ρ)
    (h : HasCIRLinkedState hν hr hT n a q c hs Q C R H stationary r d ε
      (cirIncrementJetTolerance η) p ξ
      (HasCIRPhysicalIncrementBranch hν hr hT n hs ε (cirIncrementJetTolerance η))) :
    HasCIRLinkedState hν hr hT n a q c hs Q C R H stationary r d ε
      (cirIncrementJetTolerance η) p ξ (fun Good =>
        HasCIRPhysicalFrozenBranch hν hr hT n hs ε (cirIncrementJetTolerance η)
          Good a ξ p score cov b incl) := by
  refine HasCIRLinkedState.transfer hν hr hT n a q c hs Q C R H stationary r d ε
    (cirIncrementJetTolerance η) p ξ ?_ h
  intro Good hg hinc
  have he := HasCIRPhysicalIncrementBranch.interior hν hr hT n hs ε Good a ξ score cov b incl
    hi hk hβ href htol p hprice hcb hinc
  have hj := HasCIRPhysicalInteriorBranch.forwardJoint hν hr hT n a q c hs R stationary ε
    (cirIncrementJetTolerance η) p ξ b incl hq hc hrf hp hpos hincl hprice Good hg he
  exact HasCIRPhysicalJointBranch.forwardFrozen hν hr hT n a q c hs R stationary ε
    (cirIncrementJetTolerance η) p ξ b incl ha hξ hρ Good hg hj

end DufetelleMath.MathematicalFinance
