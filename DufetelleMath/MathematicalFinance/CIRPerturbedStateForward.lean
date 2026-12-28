/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPerturbedMovingForward
import DufetelleMath.MathematicalFinance.CIRStateForward

/-! Perturbed forward equation on the continuous physical state trace. -/

open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open BanachLSV

attribute [local instance] cirJointDirectionGroup cirJointDirectionSpace

attribute [local instance] cirUniformRankedHeavyGraphGroup cirUniformRankedHeavyGraphSpace

open DufetelleMath.Analysis

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (hT : 0 < T)
  [ι₀ : ∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) false)]
  [ι₁ : ∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) true)]
  (n : ℕ) (a : ℝ) (q c : ℕ → ℝ → ℝ → ℝ)

local notation "τ" => volume.restrict (Ioc 0 T)
local notation "Θ" => Icc (0 : ℝ) T
local notation "μ" => cirEnergyMeasure ν rate ((0 : ℤ) : ℝ) false
local notation "Z" => cirScalarBochnerJetDomain hT.le (n+1)
local notation "X" => @cirPairedEnergyJet ν rate T hν hr hT.le ι₀ ι₁ n
local notation "J" => @cirPairedFluxJet ν rate T hν hr ι₀ ι₁ n
local notation "E" => cirCovarianceSourceValueJet c q
local notation "F[" U "]" => cirFluxJetCoord hν hr false (n+1) (U).val.1 0 (0 : ℤ)
local notation "G[" x "]" => (cirEnergyJetCoord hν hr hT.le false (n+1) 0 (0 : ℤ) (x).val.1).val.2
local notation "Rep[" hs "," z "," t "]" =>
  scalarPriceRepresentative hT.le hs z (clampTimeInterval hT.le t)

local notation "Eqn" => (∀ i : ℤ, CIRPhysicalJetEquation ν rate (i : ℝ) T)
local notation "U" => @IsCIRPhysicalStateSolution ν rate T hν hr hT.le ι₀ ι₁ n
local notation "L[" x "]" => cirEnergyJetCoord hν hr hT.le false (n+1) 0 (0 : ℤ) (x).val.1
local notation "Graph" => cirEnergyJetGraph (ν := ν) (rate := rate) hT.le false (0 : ℤ)
local notation "Zero" => cirJetZeroGraph (T := T) (ν := ν) (rate := rate) false (0 : ℤ)
local notation "Tr" => cirJetTrace (ν := ν) (rate := rate) hT.le false (0 : ℤ)

local notation "Dir" => (cirJointVarianceDirections T (n+1) : Type)
local notation "Param" => (cirFactorDirections T × Dir × Dir)
local notation "V" => (cirClosedEnergyGraph ν rate μ : Type)
local notation "S[" i "]" => cirClosedEnergyGraph_component ν rate μ i
local notation "Eval[" hs "," z "]" => fun t : Θ × ℝ => scalarPriceRepresentative hT.le hs z t.1 t.2
local notation "cl[" t "]" => clampTimeInterval hT.le t

/-- Weak equation using the same scalar jets and coefficient directions. -/
def IsCIRPerturbedStateForward (hs : 2 ≤ n+1) (ξ : ℝ) (p : ℝ → ℝ → ℝ)
    (e : Param) (x : X) (w y : Z) : Prop :=
  IsCIRPerturbedForwardEquation hT ν rate a ξ (c 0) Eval[hs,w] Eval[hs,y] e
    (cirPhysicalStateLaw hν hr hT n p x)

/-- The center, the signed decomposition and the physical correction
are read on the same price band and the same continuous trace. -/
def IsCIRPerturbedLightForcing (hs : 2 ≤ n+1) (ξ : ℝ) (stationary : Bool) (e : Param)
    (x : X) (w y : Z) (center f extra : J) : Prop :=
  (∀ᵐ t ∂τ, IsCIRLightCenterAt hν hr ξ ((0 : ℤ) : ℝ) a (q 0 t) (c 0 t) stationary (F[center] t)) ∧
  (∀ᵐ t ∂τ, IsCIRLightFluxDecomposition hν hr ((0 : ℤ) : ℝ) a (q 0 t) (c 0 t) (E 0 t)
      Rep[hs,w,t] Rep[hs,y,t] (G[x] t) (F[center] t) (F[f] t + F[extra] t)) ∧
  (∀ᵐ t ∂τ, ∀ b : V, (∀ᵐ z ∂μ, S[0] b z = 1) → S[1] b = 0 → S[2] b = 0 →
      HasCIRSpatialCorrection ((0 : ℤ) : ℝ) hT.le a ξ (q 0 t) (c 0) Eval[hs,w] Eval[hs,y]
        e cl[t] (b + G[x] t) (F[extra] t))

theorem IsCIRPhysicalStateSolution.forward_of_perturbed (hs : 2 ≤ n+1) (ξ : ℝ) {Q C : ℝ} (p : ℝ → ℝ → ℝ)
    (stationary : Bool) (R : Eqn)
    (hq : IsCIRBoundedPriceJet τ q (n+1) Q) (hc : IsCIRBoundedPriceJet τ c (n+2) C)
    (hrf : HasCIRMovingLightReference hν hr ξ ((0 : ℤ) : ℝ) a q c stationary p (R (0 : ℤ)))
    (hp : ∀ t : Θ, IsCIRProbabilityReference ν rate (p t.val))
    (x : X) (w y : Z) (e : Param) (center f extra : J) (hsol : U R f x)
    (hn : IsCIRNonnegativeState hν hr hT n x)
    (hflux : IsCIRPerturbedLightForcing hν hr hT n a q c hs ξ stationary e x w y center f extra) :
    IsCIRPerturbedStateForward hν hr hT n a c hs ξ p e x w y := by
  have hdef := hflux.1
  have hpair := hflux.2.1
  have hcor := hflux.2.2
  have h₀ := IsCIRPhysicalStateSolution.light hν hr hT.le n R hsol (0 : ℤ)
  let g : Zero := h₀.choose
  have hx : L[x] = Tr g := h₀.choose_spec.1
  have h₁ := (congrArg (fun u : Graph => ∀ᵐ t ∂τ,
    IsCIRLightFluxDecomposition hν hr ((0 : ℤ) : ℝ) a (q 0 t) (c 0 t) (E 0 t) Rep[hs,w,t] Rep[hs,y,t]
      (u.val.2 t) (F[center] t) (F[f] t + F[extra] t)) hx).mp hpair
  have h₂ := (congrArg (fun u : Graph => ∀ᵐ t ∂τ, ∀ b : V, (∀ᵐ z ∂μ, S[0] b z = 1) →
    S[1] b = 0 → S[2] b = 0 →
    HasCIRSpatialCorrection ((0 : ℤ) : ℝ) hT.le a ξ (q 0 t) (c 0) Eval[hs,w] Eval[hs,y]
      e cl[t] (b + u.val.2 t) (F[extra] t)) hx).mp hcor
  let K := 2 * (Real.sqrt (Real.exp (-Real.sqrt 2)))⁻¹
  let b := fun z : Z => K * cirScalarTimeJetNorm (s := n+1) hT.le z
  refine HasCIRMovingLightReference.perturbedForward hν hr ξ ((0 : ℤ) : ℝ) hT n a q c
    (ε := max (b w) (b y)) p stationary (R 0) hq hc hrf
    Eval[hs,w] Eval[hs,y] e g F[center] F[f] F[extra] h₀.choose_spec.2
    (fun t => contDiff_scalarPriceRepresentative hT.le hs w t)
    (fun t => contDiff_scalarPriceRepresentative hT.le hs y t)
    ?_ hdef h₁ h₂ Int.cast_zero (cirPhysicalStateLaw hν hr hT n p x) ?_
  · intro t z
    have hw := scalarPriceRepresentative_value_deriv_le hT.le hs w t z
    have hy := scalarPriceRepresentative_value_deriv_le hT.le hs y t z
    have h₁' := le_max_left (b w) (b y)
    have h₂' := le_max_right (b w) (b y)
    exact ⟨hw.1.trans h₁',hw.2.trans h₁',hy.1.trans h₂',hy.2.trans h₂'⟩
  · unfold HasCIRPerturbedLightLaw
    intro t
    refine ⟨hp t,?_,?_⟩
    · exact (congrArg (fun u : Graph => ∀ᵐ z ∂μ, 0 ≤ 1 + u.val.1 t z) hx).mp (hn t 0).1
    · exact congrArg (fun u : Graph => (cirPriceGammaLaw ν rate (p t.val)).withDensity
        (fun z => ENNReal.ofReal (1 + u.val.1 t z))) hx

end DufetelleMath.MathematicalFinance
