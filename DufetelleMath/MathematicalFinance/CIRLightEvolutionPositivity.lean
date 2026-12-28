/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRFreezeReference
import DufetelleMath.MathematicalFinance.CIRConstantStateGraph
import DufetelleMath.MathematicalFinance.CIRSmallIncrementPhysical

/-! The nonnegative total pivot on the light graph, including the initial and final traces. -/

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

theorem cirLightJetFacts {n : ℕ} {q c : ℕ → ℝ → ℝ → ℝ} {Q C : ℝ}
    (hq : IsCIRBoundedPriceJet τ q (n+1) Q) (hc : IsCIRBoundedPriceJet τ c (n+2) C) :
    ∀ᵐ t ∂τ, Continuous (q 0 t) ∧ ContDiff ℝ 1 (c 0 t) ∧
      (∀ x, |q 0 t x| ≤ Q ∧ |c 0 t x| ≤ C ∧ |deriv (c 0 t) x| ≤ C) ∧
      cirCovarianceSourceValueJet c q 0 t = (fun x => deriv (c 0 t) x + c 0 t x * q 0 t x) := by
  filter_upwards [hq.deriv,hc.deriv,hq.bound,hc.bound] with t h₁ h₂ hb hd
  have he (x : ℝ) : HasDerivAt (c 0 t) (c 1 t x) x := h₂ 0 (Nat.zero_lt_succ _) x
  have hx : deriv (c 0 t) = c 1 t := funext fun x => (he x).deriv
  refine ⟨continuous_iff_continuousAt.mpr fun x => (h₁ 0 (Nat.zero_lt_succ _) x).continuousAt,?_,?_,?_⟩
  · refine contDiff_one_iff_deriv.mpr ⟨fun x => (he x).differentiableAt,?_⟩
    rw [hx]
    exact continuous_iff_continuousAt.mpr fun x => (h₂ 1 (by omega) x).continuousAt
  · rw [hx]
    exact fun x => ⟨hb 0 (Nat.zero_le _) x,hd 0 (Nat.zero_le _) x,hd 1 (by omega) x⟩
  · rw [hx]
    exact funext fun x => cirCovarianceSourceValueJet_zero t x

variable [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j true)] (hT : 0 < T)
local notation "Θ" => Icc (0 : ℝ) T
local notation "Trace" => zeroTraceTimeEnergyEmbedding hT.le S[0]

/-- A signed state with sufficiently small increments has a nonnegative
shifted light trace. The multiplier bound is required on the two classical price profiles. -/
theorem HasCIRLightReference.nonneg (n : ℕ) (a₀ : ℝ) (q c : ℕ → ℝ → ℝ → ℝ)
    {Q C κ β ε : ℝ} (stationary : Bool) (P : CIRPhysicalJetEquation ν rate j T)
    (hq : IsCIRBoundedPriceJet τ q (n+1) Q) (hc : IsCIRBoundedPriceJet τ c (n+2) C)
    (hκ : 0 < κ) (hβ : 0 ≤ β)
    (hrf : HasCIRLightReference hν hr ξ j a₀ q c κ β stationary P)
    (he : 0 < ε) (htol : IsCIRLightTolerance hν hr ξ j a₀ Q C κ ε)
    (w y : ℝ → ℝ → ℝ) (g : G) (center f : F) (hu : P.light g = P.raw f)
    (hw : ∀ t, ContDiff ℝ 1 (w t)) (hy : ∀ t, ContDiff ℝ 1 (y t))
    (hsmall : ∀ t x, |w t x| ≤ ε ∧ |deriv (w t) x| ≤ ε ∧ |y t x| ≤ ε ∧ |deriv (y t) x| ≤ ε)
    (hdef : ∀ᵐ t ∂τ, IsCIRLightCenterAt hν hr ξ j a₀ (q 0 t) (c 0 t) stationary (center t))
    (hpair : ∀ᵐ t ∂τ, IsCIRLightFluxDecomposition hν hr j a₀ (q 0 t) (c 0 t)
      (cirCovarianceSourceValueJet c q 0 t) (w t) (y t) (g.val.1 t) (center t) (f t)) :
    ∀ t : Θ, ∀ᵐ z ∂μ, 0 ≤ 1 + (Trace g).val.1 t z := by
  have one := exists_cirClosedEnergyGraph_constant_one hν hr j false
  let U : V := one.choose
  have hU : ∀ᵐ z ∂μ, S[0] U z = 1 := one.choose_spec.1
  have hX : S[1] U = 0 := one.choose_spec.2.1
  have hY : S[2] U = 0 := one.choose_spec.2.2
  refine ae_nonneg_cirFrozenEvolution_pivotTrace hν hr hT.le ξ j hκ.le hβ U g hU ?_
  refine ((hrf g f hu).and (hdef.and (hpair.and (cirLightJetFacts hq hc)))).mono fun t ht => ?_
  have hj := ht.2.2.2
  have hp' := (congrArg (fun d => IsCIRLightFluxDecomposition hν hr j a₀ (q 0 t) (c 0 t)
    d (w t) (y t) (g.val.1 t) (center t) (f t)) hj.2.2.2).mp ht.2.2.1
  exact HasCIRLightReferenceAt.freeze hν hr ξ j a₀ (q 0 t) (c 0 t) (w t) (y t)
    stationary U (g.val.1 t) (g.val.2 t) (center t) (f t) hU hX hY ht.1 ht.2.1 hp' he htol hj.1 hj.2.1
    (hw t) (hy t) hj.2.2.1 (hsmall t)

end DufetelleMath.MathematicalFinance
