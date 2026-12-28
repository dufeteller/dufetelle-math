/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPerturbedGeneratorRates

/-! First-moment criterion for the full perturbed generator. -/

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal ProbabilityTheory

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false

namespace DufetelleMath.MathematicalFinance

variable {T : ℝ}

local notation "Θ" => Icc (0 : ℝ) T
local notation "Z" => (ℝ × ℝ)
local notation "U" => (Θ × ℝ)
local notation "Ω₀" => (Θ × Z)

variable (ν rate a ξ : ℝ) (c : ℝ → ℝ → ℝ) (w y : (Icc (0 : ℝ) T × ℝ) → ℝ)
  (eb es : Icc (0 : ℝ) T → ℝ → ℝ) (ev eρ : Icc (0 : ℝ) T → (ℝ × ℝ) → ℝ)

variable {Ω : Type} [MeasurableSpace Ω] (tx : Ω → (Icc (0 : ℝ) T × ℝ × ℝ))

/-- All five scalar coefficients, evaluated along the same measurable observation. -/
def HasIntegrableCIRPerturbedCoefficients (μ : Measure Ω) : Prop :=
  let V := fun i => cirMarkedPriceVariance ν rate a w ev (tx i).1 (tx i).2
  Integrable (fun i => -V i / 2) μ ∧
  Integrable (fun i => cirPerturbedFactorDrift ν rate ξ eb (tx i).1 (tx i).2.2) μ ∧
  Integrable V μ ∧
  Integrable (fun i => cirPerturbedMarketCovariance c (ξ*Real.sqrt (a*rate/ν)) y es ev eρ
    (tx i).1 (tx i).2) μ ∧
  Integrable (fun i => cirPerturbedFactorVariance ξ es (tx i).1 (tx i).2.2) μ

/-- Only the factor coordinate needs a first moment. All perturbations
and both scalar corrections enter as bounded measurable multipliers. -/
theorem hasIntegrableCIRPerturbedCoefficients {μ : Measure Ω} [IsFiniteMeasure μ]
    (ht : Measurable tx) (hz : Integrable (fun i => (tx i).2.2) μ)
    (hc : IsCIRBoundedMultiplier (fun z : Z => c z.1 z.2))
    (hw : IsCIRBoundedMultiplier w) (hy : IsCIRBoundedMultiplier y)
    (hb : IsCIRBoundedMultiplier (fun z : U => eb z.1 z.2))
    (hs : IsCIRBoundedMultiplier (fun z : U => es z.1 z.2))
    (hv : IsCIRBoundedMultiplier (fun z : Ω₀ => ev z.1 z.2))
    (hr : IsCIRBoundedMultiplier (fun z : Ω₀ => eρ z.1 z.2)) :
    HasIntegrableCIRPerturbedCoefficients ν rate a ξ c w y eb es ev eρ tx μ := by
  let k := fun b : ℝ => IsCIRBoundedMultiplier.const (Ω := Ω) b
  have hp := ht.fst.prodMk ht.snd.fst
  have hf := ht.fst.prodMk ht.snd.snd
  have he := (k 1).add (hv.comp ht)
  have he' := (k 1).add (hs.comp hf)
  have hV : Integrable (fun i => cirMarkedPriceVariance ν rate a w ev (tx i).1 (tx i).2) μ :=
    he.mul_integrable (((k 1).add (hw.comp hp)).mul_integrable
      (((hz.const_mul rate).div_const ν).const_mul a))
  have hC := (hc.comp ((measurable_subtype_coe.comp ht.fst).prodMk ht.snd.fst)).add
    ((k (ξ * Real.sqrt (a*rate/ν))).mul (hr.comp ht))
  refine ⟨hV.neg.div_const 2,?_,hV,?_,?_⟩
  · exact (((integrable_const ν).sub (hz.const_mul rate)).const_mul (ξ^2/2)).add
      ((hb.comp hf).mul_integrable ((integrable_const (1 : ℝ)).add hz))
  · exact he.sqrt.mul_integrable (he'.mul_integrable
      (((k 1).add (hy.comp hp)).mul_integrable (hC.integrable_mul hz)))
  · have hs₂ : IsCIRBoundedMultiplier (fun i => (1 + es (tx i).1 (tx i).2.2)^2) := by
      simp only [pow_two]
      exact he'.mul he'
    exact hs₂.mul_integrable (hz.const_mul (ξ^2))

end DufetelleMath.MathematicalFinance
