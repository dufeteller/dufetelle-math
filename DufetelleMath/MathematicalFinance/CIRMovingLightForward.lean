/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingLightGenerator
import DufetelleMath.MathematicalFinance.CIRLightEvolutionPositivity

/-! Forward equation for the shifted trace of a signed light evolution. -/
open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

attribute [local instance] cirUniformRankedHeavyGraphGroup cirUniformRankedHeavyGraphSpace

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (ξ j : ℝ)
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

/-- A nonnegative physical trace with the signed flux decomposition
solves the joint weak forward equation on the entire closed interval. -/
theorem HasCIRMovingLightReference.forward (n : ℕ) (a₀ : ℝ) (q c : ℕ → ℝ → ℝ → ℝ)
    {Q C ε : ℝ} (p : ℝ → ℝ → ℝ) (stationary : Bool) (P : CIRPhysicalJetEquation ν rate j T)
    (hq : IsCIRBoundedPriceJet τ q (n+1) Q) (hc : IsCIRBoundedPriceJet τ c (n+2) C)
    (hrf : HasCIRMovingLightReference hν hr ξ j a₀ q c stationary p P)
    (w y : ℝ → ℝ → ℝ) (g : G) (center f : F) (hu : P.light g = P.raw f)
    (hw : ∀ t, ContDiff ℝ 1 (w t)) (hy : ∀ t, ContDiff ℝ 1 (y t))
    (hsmall : ∀ t x, |w t x| ≤ ε ∧ |deriv (w t) x| ≤ ε ∧ |y t x| ≤ ε ∧ |deriv (y t) x| ≤ ε)
    (hdef : ∀ᵐ t ∂τ, IsCIRLightCenterAt hν hr ξ j a₀ (q 0 t) (c 0 t) stationary (center t))
    (hpair : ∀ᵐ t ∂τ, IsCIRLightFluxDecomposition hν hr j a₀ (q 0 t) (c 0 t)
      (cirCovarianceSourceValueJet c q 0 t) (w t) (y t) (g.val.1 t) (center t) (f t))
    (hj : j = 0) (ρ : Θ → Measure (ℝ × ℝ))
    (hρ : ∀ t : Θ, IsCIRProbabilityReference ν rate (p t.val) ∧
      (∀ᵐ z ∂μ, 0 ≤ 1 + (Trace g).val.1 t z) ∧
      ρ t = (cirPriceGammaLaw ν rate (p t.val)).withDensity
        (fun z => ENNReal.ofReal (1 + (Trace g).val.1 t z))) :
    IsCIRPhysicalForwardEquation hT ν rate ξ (fun t x => a₀ * (1 + w t x))
      (fun t x => c 0 t x * (1 + y t x)) ρ := by
  subst j
  refine hrf.elim fun F₀ h => h.elim fun D h => ?_
  have one := exists_cirClosedEnergyGraph_constant_one hν hr 0 false
  let U := one.choose
  have hU := one.choose_spec.1
  have hX := one.choose_spec.2.1
  have hY := one.choose_spec.2.2
  refine cirGeneratorEquation_forward hν hr hT ξ _ _ p F₀ D h.1 U hU g ρ
    (fun t => ⟨(hρ t).1,h.2.1 t.val t.prop,(hρ t).2⟩) ?_
  refine ((h.2.2 g f hu).and (hdef.and (hpair.and (cirLightJetFacts hq hc)))).mono fun t ht => ?_
  have hj := ht.2.2.2
  have hp' := (congrArg (fun d => IsCIRLightFluxDecomposition hν hr 0 a₀ (q 0 t) (c 0 t)
    d (w t) (y t) (g.val.1 t) (center t) (f t)) hj.2.2.2).mp ht.2.2.1
  exact HasCIRMovingLightReferenceAt.generator hν hr ξ a₀ (q 0 t) (c 0 t) (w t) (y t)
    (F₀ t) (D t) stationary U (g.val.1 t) (g.val.2 t) (center t) (f t) hU hX hY ht.1 ht.2.1 hp' hj.1 hj.2.1
    (hw t) (hy t) hj.2.2.1 (hsmall t)

end DufetelleMath.MathematicalFinance
