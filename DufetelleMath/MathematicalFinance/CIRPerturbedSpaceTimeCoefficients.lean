/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPerturbedGeneratorIntegrals
import DufetelleMath.MathematicalFinance.CIRSpaceTimeLaw

/-! Generator integrability on the perturbed space-time law. -/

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

/-- All drift and covariance coefficients of the same law are integrable
at each time and against the joint measure, even with arbitrary finite
time weights. -/
def HasCIRPerturbedCoefficients (ρ : Θ → Measure Z) : Prop :=
  (∀ t : Θ, HasIntegrableCIRPerturbedCoefficients ν rate a ξ c w y eb es ev eρ
    (fun z : Z => (t,z)) (ρ t)) ∧
  ∃ K : Kernel Θ Z, IsMarkovKernel K ∧ (∀ t, K t = ρ t) ∧
    ∀ (σ : Measure Θ) [IsFiniteMeasure σ], HasIntegrableCIRPerturbedCoefficients ν rate a ξ c w y eb es ev eρ
      id (σ ⊗ₘ K)

theorem HasCIRSpaceTimeLaw.perturbedCoefficients {ρ : Θ → Measure Z} (hρ : HasCIRSpaceTimeLaw ρ)
    (hc : IsCIRBoundedMultiplier (fun z : Z => c z.1 z.2))
    (hw : IsCIRBoundedMultiplier w) (hy : IsCIRBoundedMultiplier y)
    (hb : IsCIRBoundedMultiplier (fun z : U => eb z.1 z.2))
    (hs : IsCIRBoundedMultiplier (fun z : U => es z.1 z.2))
    (hv : IsCIRBoundedMultiplier (fun z : Ω₀ => ev z.1 z.2))
    (hr : IsCIRBoundedMultiplier (fun z : Ω₀ => eρ z.1 z.2)) :
    HasCIRPerturbedCoefficients ν rate a ξ c w y eb es ev eρ ρ := by
  obtain ⟨K,hK,hKt,hσ⟩ := hρ.2.2.2
  constructor
  · intro t
    have ht : IsProbabilityMeasure (ρ t) := hKt t ▸ (inferInstance : IsProbabilityMeasure (K t))
    have hi : Integrable (Prod.snd : Z → ℝ) (ρ t) := by
      refine (integrable_norm_iff measurable_snd.aestronglyMeasurable).mp ?_
      simpa only [Real.norm_eq_abs,pow_one] using (hρ.2.2.1 1).1 t
    exact hasIntegrableCIRPerturbedCoefficients ν rate a ξ c w y eb es ev eρ (fun z : Z => (t,z))
      (measurable_const.prodMk measurable_id) hi hc hw hy hb hs hv hr
  refine ⟨K,hK,hKt,?_⟩
  intro σ hfin
  have hi : Integrable (fun z : Ω₀ => z.2.2) (σ ⊗ₘ K) := by
    refine (integrable_norm_iff measurable_snd.snd.aestronglyMeasurable).mp ?_
    simpa only [Real.norm_eq_abs,pow_one] using (hσ σ).1 1
  exact hasIntegrableCIRPerturbedCoefficients ν rate a ξ c w y eb es ev eρ id
    measurable_id hi hc hw hy hb hs hv hr

end DufetelleMath.MathematicalFinance
