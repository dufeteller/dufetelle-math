/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMarketCoefficientIntegrals

/-! Space-time integrability of the calibrated generator on a physical curve. -/

open MeasureTheory Filter Set ProbabilityTheory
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

/-- All drift and covariance coefficients of the same law are integrable
at each time and against the joint measure, even with arbitrary finite
time weights. -/
def HasCIRPhysicalCoefficients (ν rate a ξ : ℝ) (c : ℝ → ℝ → ℝ)
    (w y : U → ℝ) (ρ : Θ → Measure Z) : Prop :=
  (∀ t : Θ, HasIntegrableCIRMarketCoefficients ν rate a ξ c w y
    (fun z : Z => (t,z.1)) Prod.snd (ρ t)) ∧
  ∃ K : Kernel Θ Z, IsMarkovKernel K ∧ (∀ t, K t = ρ t) ∧
    ∀ (σ : Measure Θ) [IsFiniteMeasure σ], HasIntegrableCIRMarketCoefficients ν rate a ξ c w y
      (fun z : Ω₀ => (z.1,z.2.1)) (fun z => z.2.2) (σ ⊗ₘ K)

theorem HasCIRSpaceTimeLaw.coefficients (ν rate a ξ : ℝ) (c : ℝ → ℝ → ℝ)
    {w y : U → ℝ} {ρ : Θ → Measure Z} (hρ : HasCIRSpaceTimeLaw ρ)
    (hc : Measurable (fun s : ℝ × ℝ => c s.1 s.2) ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ t x, |c t x| ≤ C)
    {h m k : U → ℝ} (he : IsCIRRelativeCalibration h m k w y)
    (hw : Measurable w) (hy : Measurable y) :
    HasCIRPhysicalCoefficients ν rate a ξ c w y ρ := by
  obtain ⟨K,hK,hKt,hσ⟩ := hρ.2.2.2
  constructor
  · intro t
    have ht : IsProbabilityMeasure (ρ t) := hKt t ▸ (inferInstance : IsProbabilityMeasure (K t))
    have hi : Integrable (Prod.snd : Z → ℝ) (ρ t) := by
      refine (integrable_norm_iff measurable_snd.aestronglyMeasurable).mp ?_
      simpa only [Real.norm_eq_abs,pow_one] using (hρ.2.2.1 1).1 t
    exact hasIntegrableCIRMarketCoefficients ν rate a ξ c w y (fun z : Z => (t,z.1))
      Prod.snd (measurable_const.prodMk measurable_fst) hi hc he hw hy
  refine ⟨K,hK,hKt,?_⟩
  intro σ hfin
  have hi : Integrable (fun z : Ω₀ => z.2.2) (σ ⊗ₘ K) := by
    refine (integrable_norm_iff measurable_snd.snd.aestronglyMeasurable).mp ?_
    simpa only [Real.norm_eq_abs,pow_one] using (hσ σ).1 1
  exact hasIntegrableCIRMarketCoefficients ν rate a ξ c w y (fun z : Ω₀ => (z.1,z.2.1))
    (fun z => z.2.2) (measurable_fst.prodMk measurable_snd.fst) hi hc he hw hy

end DufetelleMath.MathematicalFinance
