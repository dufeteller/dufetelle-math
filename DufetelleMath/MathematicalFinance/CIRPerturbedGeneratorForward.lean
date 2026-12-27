/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPerturbedGeneratorBalance
import DufetelleMath.MathematicalFinance.CIRGeneratorForward

/-! Physical weak forward equation for the complete perturbed generator. -/

open Filter MeasureTheory InnerProductSpace Set
open scoped ENNReal RealInnerProductSpace ContDiff

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis DufetelleMath.MeasureTheory

attribute [local instance] cirJointDirectionGroup cirJointDirectionSpace

attribute [local instance] cirUniformRankedHeavyGraphGroup cirUniformRankedHeavyGraphSpace

variable {ν rate T : ℝ} {s : ℕ} (hν : 1 < ν) (hr : 0 < rate) (hT : 0 < T)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate 0 false)]

local notation "μ" => cirEnergyMeasure ν rate 0 false
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "Θ" => Icc (0 : ℝ) T
local notation "V" => (cirClosedEnergyGraph ν rate μ : Type)
local notation "H" => (Lp ℝ 2 μ : Type)
local notation "B" => (Lp ℝ ⊤ μ : Type)
local notation "S[" i "]" => cirClosedEnergyGraph_component ν rate μ i
local notation "G" => cirPhysicalJetTimeGraph ν rate 0 T false
local notation "Z" => (ℝ × ℝ)
local notation "Tr[" g "]" => zeroTracePivotTrace hT.le S[0] g

local notation "Dir" => (cirJointVarianceDirections T s : Type)
local notation "Param" => (cirFactorDirections T × Dir × Dir)
local notation "I" => (Θ × ℝ)
local notation "W[" w "," t "]" => (fun x : ℝ => 1+(w) ((t),x))
local notation "R[" l "]" => cirPhysicalFluxPairSource hν hr 0 false l 0
local notation "cl[" t "]" => clampTimeInterval hT.le t

/-- Weak equation against every smooth compact test of the two coordinates,
including tests whose values or derivatives at zero factor are nonzero. -/
def IsCIRPerturbedForwardEquation (ν rate a ξ : ℝ) (c : ℝ → ℝ → ℝ)
    (w p : I → ℝ) (e : Param) (ρ : Θ → Measure Z) : Prop :=
  ∀ φ : Z → ℝ, IsCIRGeneratorTest φ →
    let b := fun t => ∫ z, cirPerturbedSpatialGenerator ν rate a ξ c w p e cl[t] φ z ∂ρ cl[t]
    IntegrableOn b (Ioc 0 T) ∧ ∀ t : Θ,
      (∫ z, φ z ∂ρ t) - (∫ z, φ z ∂ρ ⟨0,le_rfl,hT.le⟩) = ∫ s in Ioc 0 t.val, b s

/-- The state measure agrees with the trace of the localized graph. -/
def IsCIRPerturbedMeasureTrace (P f : ℝ → ℝ → ℝ) (g : G) (ρ : Θ → Measure Z) : Prop :=
  IsCIRPhysicalMeasureTrace (ν := ν) (rate := rate) P f (Tr[g]) ρ

/-- The state measure satisfies the weak generator identity at every date.
The initial point is the continuous zero perturbation trace. -/
theorem cirPerturbedEquation_forward (a ξ : ℝ) (c P f d : ℝ → ℝ → ℝ) (w p : I → ℝ) (e : Param)
    (hf : IsCIRMovingRatio T f d) (U : V) (hU : ∀ᵐ z ∂μ, S[0] U z = 1)
    (g : G) (ρ : Θ → Measure Z)
    (hh : IsCIRPerturbedMeasureTrace (ν := ν) (rate := rate) hT P f g ρ)
    (he : ∀ᵐ t ∂τ, IsCIRPerturbedEquationAt hν hr hT a ξ c w p e cl[t] (f t) (d t)
      (U + g.val.1 t) (g.val.2 t)) :
    IsCIRPerturbedForwardEquation hT ν rate a ξ c w p e ρ := by
  unfold IsCIRPerturbedMeasureTrace at hh
  intro φ hφ b
  have he' := (mem_timeContinuousImageGraph_iff hT.le S[0] (Tr[g]) g.val.1).mp
    (zeroTracePivotTrace_spec hT.le S[0] g).2.1
  have hb : ∀ᵐ t ∂τ, cirPerturbedGeneratorIntegral a ξ c w p e cl[t] (f t) (U + g.val.1 t) φ = b t := by
    refine (he'.and (ae_restrict_mem measurableSet_Ioc)).mono fun t ht => ?_
    let ψ := cirPerturbedSpatialGenerator ν rate a ξ c w p e cl[t] φ
    refine Eq.trans ?_ (IsCIRPhysicalMeasureTrace.integral hν hr hh cl[t] ψ).symm
    have hval : (cl[t]).val = t :=
      congrArg Subtype.val (clampTimeInterval_apply_of_mem hT.le (Ioc_subset_Icc_self ht.2))
    have hsum : S[0] (U + g.val.1 t) = S[0] U + Tr[g] cl[t] :=
      (map_add S[0] U (g.val.1 t)).trans (congrArg (S[0] U + ·) ht.1.symm)
    refine integral_congr_ae ?_
    refine ((Lp.coeFn_add (S[0] U) (Tr[g] cl[t])).and hU).mono fun z hz => ?_
    have h₀ := (congrArg (fun h : H => h z) hsum).trans (hz.1.trans (congrArg (· + _) hz.2))
    exact congrArg₂ (· * ·) h₀ (congrArg (fun r => f r z.1 * ψ z) hval.symm)
  have h := cirPerturbedEquation_balance hν hr hT a ξ c f d w p e hf U g he φ hφ
  refine ⟨h.1.congr hb,?_⟩
  let v := h.2.choose
  have hv := h.2.choose_spec
  have obs (t : Θ) : (∫ z, φ z ∂ρ t) = ⟪S[0] U + Tr[g] t,v t.val⟫_ℝ :=
    (IsCIRPhysicalMeasureTrace.integral hν hr hh t φ).trans
      (inner_cirLightTrace_test 0 (S[0] U) (Tr[g] t) (v t.val) (f t.val) φ hU
        (hv.1 t.val t.prop)).symm
  let t₀ : Θ := ⟨0,le_rfl,hT.le⟩
  have h₀ : (∫ z, φ z ∂ρ t₀) = ⟪S[0] U,v 0⟫_ℝ :=
    (obs t₀).trans (congrArg (fun a : H => ⟪a,v 0⟫_ℝ)
      ((congrArg (S[0] U + ·) (zeroTracePivotTrace_spec hT.le S[0] g).1).trans (add_zero _)))
  intro t
  refine (congrArg₂ (· - ·) (obs t) h₀).trans ((hv.2 t).trans ?_)
  exact integral_congr_ae (hb.filter_mono
    (ae_mono (Measure.restrict_mono (Ioc_subset_Ioc_right t.prop.2) le_rfl)))

end DufetelleMath.MathematicalFinance
