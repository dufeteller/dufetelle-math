/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPhysicalMeasureTrace

/-! The physical forward equation of a frozen light evolution, including at the factor boundary. -/

open Filter MeasureTheory InnerProductSpace Set
open scoped ENNReal RealInnerProductSpace ContDiff

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis DufetelleMath.MeasureTheory

attribute [local instance] cirUniformRankedHeavyGraphGroup cirUniformRankedHeavyGraphSpace

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (hT : 0 < T)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate 0 false)]

local notation "μ" => cirEnergyMeasure ν rate 0 false
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "Θ" => Icc (0 : ℝ) T
local notation "V" => (cirClosedEnergyGraph ν rate μ : Type)
local notation "H" => (Lp ℝ 2 μ : Type)
local notation "S[" i "]" => cirClosedEnergyGraph_component ν rate μ i
local notation "G" => cirPhysicalJetTimeGraph ν rate 0 T false
local notation "Z" => (ℝ × ℝ)
local notation "Tr[" g "]" => zeroTracePivotTrace hT.le S[0] g

/-- The light evolution with zero perturbation trace induces the
forward equation in physical measure, with tests on the whole plane. -/
theorem cirGeneratorEquation_forward (ξ : ℝ) (A C p f d : ℝ → ℝ → ℝ)
    (hf : IsCIRMovingRatio T f d) (U : V) (hU : ∀ᵐ z ∂μ, S[0] U z = 1)
    (g : G) (ρ : Θ → Measure Z)
    (hh : IsCIRPhysicalMeasureTrace (ν := ν) (rate := rate) p f (Tr[g]) ρ)
    (he : ∀ᵐ t ∂τ, IsCIRGeneratorEquationAt hν hr ξ (A t) (C t) (f t) (d t)
      (U + g.val.1 t) (g.val.2 t)) :
    IsCIRPhysicalForwardEquation hT ν rate ξ A C ρ := by
  intro φ hφ b
  have he' := (mem_timeContinuousImageGraph_iff hT.le S[0] (Tr[g]) g.val.1).mp
    (zeroTracePivotTrace_spec hT.le S[0] g).2.1
  have hb := IsCIRPhysicalMeasureTrace.generator_ae hν hr hT hh (fun s => g.val.1 s)
    he' ξ A C U hU φ
  have h := cirGeneratorEquation_balance hν hr hT ξ A C f d hf U g he φ hφ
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
