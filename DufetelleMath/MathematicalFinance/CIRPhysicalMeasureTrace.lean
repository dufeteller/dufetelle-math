/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRGeneratorBalance
import DufetelleMath.MathematicalFinance.CIRPhysicalTraceIntegral

/-! Weak physical evolution on the full price and factor plane. -/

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
local notation "Z" => (ℝ × ℝ)
/-- A physical measure curve represented by the trace of the light
evolution with unit initial relative density. -/
def IsCIRPhysicalMeasureTrace (p f : ℝ → ℝ → ℝ) (w : Θ → H) (ρ : Θ → Measure Z) : Prop :=
  ∀ t : Θ, IsCIRProbabilityReference ν rate (p t.val) ∧
    (∀ x, f t.val x = p t.val x / cirPriceBandWeight 0 x) ∧
    (∀ᵐ z ∂μ, 0 ≤ 1 + w t z) ∧
    ρ t = (cirPriceGammaLaw ν rate (p t.val)).withDensity
      (fun z => ENNReal.ofReal (1 + w t z))

/-- Forward equation against every smooth compact test of both physical
variables on the whole plane. The values at both endpoints are included. -/
def IsCIRPhysicalForwardEquation (ν rate ξ : ℝ) (A C : ℝ → ℝ → ℝ) (ρ : Θ → Measure Z) : Prop :=
  ∀ φ : Z → ℝ, IsCIRGeneratorTest φ →
    let b := fun s => ∫ z, cirPhysicalSpatialGenerator ν rate ξ (A s) (C s) φ z
      ∂ρ (clampTimeInterval hT.le s)
    IntegrableOn b (Ioc 0 T) ∧ ∀ t : Θ,
      (∫ z, φ z ∂ρ t) - (∫ z, φ z ∂ρ ⟨0,le_rfl,hT.le⟩) = ∫ s in Ioc 0 t.val, b s

omit [IsLocallyFiniteMeasure μ] in
include hν hr in
theorem IsCIRPhysicalMeasureTrace.integral {p f : ℝ → ℝ → ℝ} {w : Θ → H} {ρ : Θ → Measure Z}
    (hh : IsCIRPhysicalMeasureTrace (ν := ν) (rate := rate) p f w ρ) (t : Θ) (ψ : Z → ℝ) :
    (∫ z, ψ z ∂ρ t) = ∫ z, (1 + w t z) * (f t.val z.1 * ψ z) ∂μ := by
  have ht := hh t
  refine (congrArg (fun m : Measure Z => ∫ z, ψ z ∂m) ht.2.2.2).trans ?_
  exact integral_cirPriceGammaLaw_relative hν hr 0 (p t.val) (f t.val)
    ht.1 ht.2.1 (w t) ht.2.2.1 ψ

include hν hr in
theorem IsCIRPhysicalMeasureTrace.generator_ae {p f : ℝ → ℝ → ℝ} {w : Θ → H} {ρ : Θ → Measure Z}
    (hh : IsCIRPhysicalMeasureTrace (ν := ν) (rate := rate) p f w ρ)
    (g : ℝ → V) (he : ∀ᵐ t ∂τ, w (clampTimeInterval hT.le t) = S[0] (g t))
    (ξ : ℝ) (A C : ℝ → ℝ → ℝ) (U : V) (hU : ∀ᵐ z ∂μ, S[0] U z = 1) (φ : Z → ℝ) :
    ∀ᵐ t ∂τ, cirGeneratorIntegral (ν := ν) (rate := rate) ξ (A t) (C t) (f t) (U + g t) φ =
      ∫ z, cirPhysicalSpatialGenerator ν rate ξ (A t) (C t) φ z ∂ρ (clampTimeInterval hT.le t) := by
  refine (he.and (ae_restrict_mem measurableSet_Ioc)).mono fun t h => ?_
  have ht := h.1
  have ht' := h.2
  have htest := IsCIRPhysicalMeasureTrace.integral hν hr (p := p) (f := f) (w := w) (ρ := ρ)
    hh (clampTimeInterval hT.le t) (cirPhysicalSpatialGenerator ν rate ξ (A t) (C t) φ)
  refine Eq.trans ?_ htest.symm
  change w (clampTimeInterval hT.le t) = S[0] (g t) at ht
  have hval : (clampTimeInterval hT.le t).val = t :=
    congrArg Subtype.val (clampTimeInterval_apply_of_mem hT.le (Ioc_subset_Icc_self ht'))
  have hsum : S[0] (U + g t) = S[0] U + w (clampTimeInterval hT.le t) :=
    (map_add S[0] U (g t)).trans (congrArg (S[0] U + ·) ht.symm)
  have hobs : ∀ᵐ z ∂μ, S[0] (U + g t) z = 1 + w (clampTimeInterval hT.le t) z := by
    refine ((Lp.coeFn_add (S[0] U) (w (clampTimeInterval hT.le t))).and hU).mono fun z hz => ?_
    exact (congrArg (fun h : H => h z) hsum).trans (hz.1.trans (congrArg (· + _) hz.2))
  unfold cirGeneratorIntegral
  apply integral_congr_ae
  refine hobs.mono fun z hz => ?_
  exact congrArg₂ (· * ·) hz
    (congrArg (fun r => f r z.1 * cirPhysicalSpatialGenerator ν rate ξ (A t) (C t) φ z) hval.symm)

end DufetelleMath.MathematicalFinance
