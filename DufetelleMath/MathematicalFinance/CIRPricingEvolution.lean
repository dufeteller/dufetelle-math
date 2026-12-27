/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPricingReference
import DufetelleMath.MathematicalFinance.CIRBandEvolution
import DufetelleMath.MathematicalFinance.CIRBandStepsGenerator

/-! A positive evolution of signed physical densities on the original market clock. -/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

variable {ν rate T T₀ : ℝ}

local notation "μ" => cirEnergyMeasure ν rate 0 false
local notation "H" => (Lp ℝ 2 μ : Type)
local notation "Op" => (H →L[ℝ] H)
local notation "Path" => (ℝ → ℝ → ℝ)
local notation "Θ" => Icc (0 : ℝ) T

/-- The family acts on the whole pivot, including signed initial data.
A test of the generator is allowed to be nonzero at the boundary. -/
def IsCIRPricingEvolution (T ξ : ℝ) (Q A C : Path) (Z : ℝ → ℝ → Op) : Prop :=
  (∀ s t, s ≤ t → ∀ v : H, (∀ᵐ z ∂μ, 0 ≤ v z) → ∀ᵐ z ∂μ, 0 ≤ Z s t v z) ∧
  (∀ s, Z s s = ContinuousLinearMap.id ℝ H) ∧
  (∀ s t u, s ≤ t → t ≤ u → (Z t u).comp (Z s t) = Z s u) ∧
  ∀ s t, 0 ≤ s → s ≤ t → t ≤ T → ∀ v : H,
    ContinuousOn (fun u => Z s (s+u) v) (Icc 0 (t-s)) ∧
    (∫ z, Z s t v z ∂cirPriceGammaLaw ν rate (Q t)) =
      (∫ z, v z ∂cirPriceGammaLaw ν rate (Q s)) ∧
    ∀ φ : ℝ × ℝ → ℝ, IsCIRGeneratorTest φ →
      let b := fun u => ∫ z, Z s (s+u) v z *
        cirPhysicalSpatialGenerator ν rate ξ (A (s+u)) (C (s+u)) φ z
          ∂cirPriceGammaLaw ν rate (Q (s+u))
      IntegrableOn b (Ioc 0 (t-s)) ∧
        (∫ z, Z s t v z * φ z ∂cirPriceGammaLaw ν rate (Q t)) -
        (∫ z, v z * φ z ∂cirPriceGammaLaw ν rate (Q s)) = ∫ u in Ioc 0 (t-s), b u

variable (hν : 1 < ν) (hr : 0 < rate) (hT : 0 ≤ T) (ξ : ℝ)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate 0 false)]

variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {a : ℝ} {q c r : Icc (0 : ℝ) T₀ → ℝ → ℝ} {ι : Icc (0 : ℝ) T → Icc (0 : ℝ) T₀}
    {w p : D → Icc (0 : ℝ) T × ℝ → ℝ} {y₀ : D}

local notation "cl" => clampTimeInterval hT
local notation "read[" w "]" => fun t x => w y₀ (cl t,x)
local notation "diff[" w "]" => fun t => deriv (fun x => w y₀ (cl t,x))
local notation "Step" => IsCIRBandStep hν hr ξ 0 a (q ∘ ι ∘ cl) (c ∘ ι ∘ cl) (r ∘ ι ∘ cl)
  (read[w]) (diff[w]) (read[p])

/-- All the independently priced schedules use a single evolution on
the actual clock. Its coefficients are the same observed increments. -/
theorem HasCIRBandPriceAdjoint.pricingEvolution {Q : Path}
    (h : HasCIRBandPriceAdjoint hν hr ξ 0 a q c r ι w
      (fun y z => deriv (fun x => w y (z.1,x)) z.2) p y₀)
    (href : HasCIRPricingReference ν rate Q q c r ι)
    (hw : ∀ t, ContDiff ℝ 1 (fun x => w y₀ (t,x)))
    (hp : ∀ t, Continuous (fun x => p y₀ (t,x))) :
    ∃ Z : ℝ → ℝ → Op, (∀ s t, s ≤ t → Step s t (Z s t)) ∧
      IsCIRPricingEvolution T ξ Q (fun t x => a*(1+w y₀ (cl t,x)))
        (fun t x => c (ι (cl t)) x*(1+p y₀ (cl t,x))) Z := by
  have he := HasCIRBandPriceAdjoint.evolution hν hr ξ 0 (D := D) (I := Θ)
    (a := a) (q := q) (c := c) (r := r) (ι := ι) (w := w) (p := p) (y₀ := y₀)
    (d := fun y z => deriv (fun x => w y (z.1,x)) z.2) (θ := cl) (@h) (clampTimeInterval hT).measurable
  have hd := HasCIRPricingReference.profile hT href
    (fun t x => w y₀ (t,x)) (fun t x => p y₀ (t,x)) hw hp
  refine he.elim fun Z hz => hd.elim fun f h₀ => h₀.elim fun g hg =>
    ⟨Z,hz.1,hz.2.1,hz.2.2.1,hz.2.2.2.1,?_⟩
  intro s t hs hst ht v
  have hi (b : ℝ) (hb : s ≤ b) (_ : b ≤ t) := hz.1 s b hb
  refine ⟨continuousOn_cirBandSteps hν hr ξ hi hst v,?_,?_⟩
  · exact IsCIRBandStep.mass hν hr ξ (hz.1 s t hst) hs ht hg.2 hg.1 v
  · exact fun φ hφ => cirBandSteps_generator hν hr ξ hi hs hst ht hg.2 hg.1 v φ hφ

end DufetelleMath.MathematicalFinance
