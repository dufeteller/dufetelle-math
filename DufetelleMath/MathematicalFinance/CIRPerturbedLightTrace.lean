/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPerturbedMovingForward

/-! The exact total-state trace underlying the forward equation. -/

open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

attribute [local instance] cirUniformRankedHeavyGraphGroup cirUniformRankedHeavyGraphSpace

attribute [local instance] cirJointDirectionGroup cirJointDirectionSpace

variable {ν rate T : ℝ} {s : ℕ} (hν : 1 < ν) (hr : 0 < rate) (ξ j : ℝ)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]

local notation "μ" => cirEnergyMeasure ν rate j false
local notation "τ" => volume.restrict (Ioc (0 : ℝ) T)
local notation "V" => (cirClosedEnergyGraph ν rate μ : Type)
local notation "G" => cirPhysicalJetTimeGraph ν rate j T false
local notation "F" => cirPhysicalJetSource ν rate j T false
local notation "B" => (Lp ℝ ⊤ μ : Type)
local notation "H" => (Lp ℝ 2 μ : Type)
local notation "S[" i "]" => cirClosedEnergyGraph_component ν rate μ i
local notation "R[" l "]" => cirPhysicalFluxPairSource hν hr j false l 0
local notation "Loc" => cirLocalSpatialForm hν hr ξ j false
local notation "Full" => cirFullLinearizedSpatialForm hν hr j ξ
local notation "BC" => BoundedContinuousFunction ℝ ℝ
local notation "P[" g "]" => cirPriceCoefficientLiftWeight hν hr j false (cirBoundedPriceCoefficient j g)

variable [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j true)] (hT : 0 < T)
local notation "Θ" => Icc (0 : ℝ) T
local notation "Trace" => zeroTraceTimeEnergyEmbedding hT.le S[0]

local notation "Dir" => (cirJointVarianceDirections T s : Type)
local notation "Param" => (cirFactorDirections T × Dir × Dir)
local notation "I" => (Θ × ℝ)
local notation "cl[" t "]" => clampTimeInterval hT.le t
local notation "W[" w "," t "]" => (fun x : ℝ => (w) ((t),x))

section Central
local notation "μ₀" => cirEnergyMeasure ν rate 0 false
local notation "V₀" => (cirClosedEnergyGraph ν rate μ₀ : Type)
local notation "G₀" => cirPhysicalJetTimeGraph ν rate 0 T false
local notation "S₀" => cirClosedEnergyGraph_component ν rate μ₀ 0

/-- Weak total-state data that identify the one-date marginals.
No path law and no assumption on transition kernels occurs here. -/
def HasCIRPerturbedTotalTrace (a : ℝ) (c p : ℝ → ℝ → ℝ) (w y : I → ℝ)
    (e : Param) (ρ : Θ → Measure (ℝ × ℝ)) : Prop :=
  let _ := cirEnergyMeasure_locallyFinite (zero_lt_one.trans hν) hr 0 false
  ∃ (v : V₀) (x : G₀) (f d : ℝ → ℝ → ℝ),
    (∀ᵐ z ∂μ₀, S₀ v z = 1) ∧ IsCIRMovingRatio T f d ∧
    (∀ t ∈ Icc 0 T, ∀ z, f t z = p t z / cirPriceBandWeight 0 z) ∧
    (∀ t : Θ, ρ t = (cirPriceGammaLaw ν rate (p t.val)).withDensity
      (fun z => ENNReal.ofReal (1 + (zeroTraceTimeEnergyEmbedding hT.le S₀ x).val.1 t z))) ∧
    ∀ᵐ t ∂τ, IsCIRPerturbedEquationAt hν hr hT a ξ c w y e cl[t]
      (f t) (d t) (v+x.val.1 t) (x.val.2 t)

end Central

/-- Keep the total trace when transferring the extra spatial forcing. -/
theorem HasCIRMovingLightReference.perturbedTotalTrace (n : ℕ) (a₀ : ℝ) (q c : ℕ → ℝ → ℝ → ℝ)
    {Q C ε : ℝ} (p : ℝ → ℝ → ℝ) (stationary : Bool) (P : CIRPhysicalJetEquation ν rate j T)
    (hq : IsCIRBoundedPriceJet τ q (n+1) Q) (hc : IsCIRBoundedPriceJet τ c (n+2) C)
    (hrf : HasCIRMovingLightReference hν hr ξ j a₀ q c stationary p P)
    (w y : I → ℝ) (e : Param) (g : G) (center f extra : F) (hu : P.light g = P.raw f)
    (hw : ∀ t : Θ, ContDiff ℝ 1 W[w,t]) (hy : ∀ t : Θ, ContDiff ℝ 1 W[y,t])
    (hsmall : ∀ t : Θ, ∀ x, |w (t,x)| ≤ ε ∧ |deriv W[w,t] x| ≤ ε ∧
        |y (t,x)| ≤ ε ∧ |deriv W[y,t] x| ≤ ε)
    (hdef : ∀ᵐ t ∂τ, IsCIRLightCenterAt hν hr ξ j a₀ (q 0 t) (c 0 t) stationary (center t))
    (hpair : ∀ᵐ t ∂τ, IsCIRLightFluxDecomposition hν hr j a₀ (q 0 t) (c 0 t)
      (cirCovarianceSourceValueJet c q 0 t) W[w,cl[t]] W[y,cl[t]] (g.val.1 t) (center t) (f t + extra t))
    (hcor : ∀ᵐ t ∂τ, ∀ U : V, (∀ᵐ z ∂μ, S[0] U z = 1) → S[1] U = 0 → S[2] U = 0 →
      HasCIRSpatialCorrection j hT.le a₀ ξ (q 0 t) (c 0) w y e cl[t] (U + g.val.1 t) (extra t))
    (hj : j = 0) (ρ : Θ → Measure (ℝ × ℝ))
    (hρ : HasCIRPerturbedLightLaw (ν := ν) (rate := rate) j hT p g ρ) :
    HasCIRPerturbedTotalTrace hν hr ξ hT a₀ (c 0) p w y e ρ := by
  unfold HasCIRPerturbedLightLaw at hρ
  subst j
  refine hrf.elim fun F₀ h => h.elim fun D h => ?_
  have one := exists_cirClosedEnergyGraph_constant_one hν hr 0 false
  let U := one.choose
  have hU := one.choose_spec.1
  have hX := one.choose_spec.2.1
  have hY := one.choose_spec.2.2
  refine ⟨U,g,F₀,D,hU,h.1,h.2.1,fun t => (hρ t).2.2,?_⟩
  have h₀ := h.2.2 g f hu
  filter_upwards [h₀,hdef,hpair,hcor,cirLightJetFacts hq hc,ae_restrict_mem measurableSet_Ioc]
    with t ht hd hp he hj hmem
  have ht' : (cl[t]).val = t :=
    congrArg Subtype.val (clampTimeInterval_apply_of_mem hT.le (Ioc_subset_Icc_self hmem))
  have hp' := (congrArg (fun d => IsCIRLightFluxDecomposition hν hr 0 a₀ (q 0 t) (c 0 t)
    d W[w,cl[t]] W[y,cl[t]] (g.val.1 t) (center t) (f t + extra t)) hj.2.2.2).mp hp
  have hct := congrArg (c 0) ht'
  refine HasCIRMovingLightReferenceAt.perturbed hν hr hT ξ a₀ (q 0 t) (c 0) w y e cl[t]
    (F₀ t) (D t) stationary U (g.val.1 t) (g.val.2 t) (center t) (f t) (extra t) hU hX hY
    (Q := Q) (C := C) ?_ ?_ ?_ (he U hU hX hY) hj.1 ?_ (hw cl[t]) (hy cl[t]) ?_ (hsmall cl[t])
  · exact (congrArg (fun r => HasCIRMovingLightReferenceAt hν hr ξ 0 a₀ (q 0 t) r
      (F₀ t) (D t) stationary (g.val.1 t) (g.val.2 t) (f t)) hct).mpr ht
  · exact (congrArg (fun r => IsCIRLightCenterAt hν hr ξ 0 a₀ (q 0 t) r stationary (center t))
      hct).mpr hd
  · exact (congrArg (fun r => IsCIRLightFluxDecomposition hν hr 0 a₀ (q 0 t) r
      (fun x => deriv r x + r x * q 0 t x) W[w,cl[t]] W[y,cl[t]]
      (g.val.1 t) (center t) (f t + extra t)) hct).mpr hp'
  · exact (congrArg (ContDiff ℝ 1) hct).mpr hj.2.1
  · exact (congrArg (fun r => ∀ x, |q 0 t x| ≤ Q ∧ |r x| ≤ C ∧ |deriv r x| ≤ C)
      hct).mpr hj.2.2.1

end DufetelleMath.MathematicalFinance
