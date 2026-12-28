/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMassPaths
import DufetelleMath.MathematicalFinance.CIRProbabilityReference
import DufetelleMath.MathematicalFinance.CIRMarketStatePositivity

/-! Physical probability measures of nonnegative two-weight states. -/

open Filter MeasureTheory Set InnerProductSpace
open scoped ENNReal RealInnerProductSpace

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
  (n : ℕ)

local notation "Θ" => Icc (0 : ℝ) T
local notation "μ" => cirEnergyMeasure ν rate ((0 : ℤ) : ℝ) false
local notation "S" => cirClosedEnergyGraph_component ν rate μ 0
local notation "X" => @cirPairedEnergyJet ν rate T hν hr hT.le ι₀ ι₁ n
local notation "J" => @cirPairedFluxJet ν rate T hν hr ι₀ ι₁ n
local notation "Eqn" => (∀ i : ℤ, CIRPhysicalJetEquation ν rate (i : ℝ) T)
local notation "L[" x "]" => cirEnergyJetCoord hν hr hT.le false (n+1) 0 (0 : ℤ) (x).val.1
local notation "Graph" => cirEnergyJetGraph (ν := ν) (rate := rate) hT.le false (0 : ℤ)

variable (p : ℝ → ℝ → ℝ)

/-- The physical joint measure obtained from the continuous light trace. -/
noncomputable def cirPhysicalStateLaw (x : X) (t : Θ) : Measure (ℝ × ℝ) :=
  (cirPriceGammaLaw ν rate (p t.val)).withDensity
    (fun z => ENNReal.ofReal (1 + L[x].val.1 t z))

/-- The initial product law, zero perturbation mass and probability at
every date, including the right endpoint. -/
def IsCIRProbabilityState (x : X) : Prop :=
  cirPhysicalStateLaw hν hr hT n p x ⟨0,le_rfl,hT.le⟩ = cirPriceGammaLaw ν rate (p 0) ∧
  ∀ t : Θ, Integrable (fun z => L[x].val.1 t z) (cirPriceGammaLaw ν rate (p t.val)) ∧
    (∫ z, L[x].val.1 t z ∂cirPriceGammaLaw ν rate (p t.val)) = 0 ∧
    IsProbabilityMeasure (cirPhysicalStateLaw hν hr hT n p x t)

theorem IsCIRPhysicalStateSolution.probability (R : Eqn)
    (hp : ∀ t : Θ, IsCIRProbabilityReference ν rate (p t.val))
    (hbal : HasCIRMassBalance hT ((0 : ℤ) : ℝ) p (R 0))
    {f : J} {x : X} (hs : IsCIRPhysicalStateSolution hν hr hT.le n R f x)
    (hpos : IsCIRNonnegativeState hν hr hT n x) :
    IsCIRProbabilityState hν hr hT n p x := by
  have h₀ := IsCIRPhysicalStateSolution.light hν hr hT.le n R hs 0
  let g := h₀.choose
  have hx (t : Θ) : L[x].val.1 t = zeroTracePivotTrace hT.le S g t :=
    congrArg (fun w : Graph => w.val.1 t) h₀.choose_spec.1
  constructor
  · let t₀ : Θ := ⟨0,le_rfl,hT.le⟩
    exact cirPriceGammaLaw_zeroPerturbation hν hr ((0 : ℤ) : ℝ) (p 0) (hp t₀).1
      (L[x].val.1 t₀) ((hx t₀).trans (zeroTracePivotTrace_spec hT.le S g).1)
  intro t
  have hv := hbal g _ h₀.choose_spec.2 t
  let v := hv.choose
  let u := L[x].val.1 t
  have he : inner ℝ u v = 0 :=
    (congrArg (fun w : Lp ℝ 2 μ => inner ℝ w v) (hx t)).trans hv.choose_spec.2
  have ha := hp t
  have hi := cirLightEnergyMeasure_integral_reference hν hr ((0 : ℤ) : ℝ)
    (p t.val) ha.1 ha.2.1 v u hv.choose_spec.1
  let _ : IsProbabilityMeasure
      ((volume.withDensity (ENNReal.ofReal ∘ p t.val)).prod (ProbabilityTheory.gammaMeasure ν rate)) :=
    ha.2.2
  exact ⟨hi.1,hi.2.trans he,isProbabilityMeasure_cirRelativeLaw hν hr ((0 : ℤ) : ℝ)
    (p t.val) ha.1 ha.2.1 v u hv.choose_spec.1 (hpos t 0).1 he⟩

end DufetelleMath.MathematicalFinance
