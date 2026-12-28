/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRSpaceTimeLaw
import DufetelleMath.MathematicalFinance.CIRPhysicalGeneratorTest

/-! Uniform integrable bounds for tests with linear growth in the factor. -/

open Filter MeasureTheory Set
open scoped Topology

set_option autoImplicit false
set_option Elab.async false

namespace DufetelleMath.MathematicalFinance

variable {T : ℝ}
local notation "Θ" => Icc (0 : ℝ) T
local notation "Z" => (ℝ × ℝ)

theorem HasCIRSpaceTimeLaw.linear_bound {ρ : Θ → Measure Z} (hρ : HasCIRSpaceTimeLaw ρ)
    (B : ℝ) (hB : 0 ≤ B) :
    ∃ L : ℝ, ∀ t : Θ, Integrable (fun z : Z => B * (1 + |z.2|)) (ρ t) ∧
      (∫ z, B * (1 + |z.2|) ∂ρ t) ≤ L := by
  have h₁ := hρ.2.2.1 1
  have hint : ∀ t, Integrable (fun z : Z => |z.2|) (ρ t) := by simpa only [pow_one] using h₁.1
  have hcont : Continuous (fun t => ∫ z, |z.2| ∂ρ t) := by simpa only [pow_one] using h₁.2
  obtain ⟨K,hK⟩ := (isCompact_univ (X := Θ)).exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨B * (1 + K),?_⟩
  intro t
  have hp : IsProbabilityMeasure (ρ t) := hρ.1.choose_spec t ▸
    (inferInstance : IsProbabilityMeasure (hρ.1.choose t : Measure Z))
  have hi : Integrable (fun _ : Z => (1 : ℝ)) (ρ t) := integrable_const 1
  refine ⟨(hi.add (hint t)).const_mul B,?_⟩
  rw [integral_const_mul, integral_add hi (hint t), integral_const, probReal_univ, one_smul]
  exact mul_le_mul_of_nonneg_left (add_le_add_right ((le_abs_self _).trans (hK t (mem_univ t))) _) hB

/-- Spatial dominated convergence applies separately at each date, with
an integral bound independent of the date. -/
theorem cirFactorLinear_dominated {μ : Measure Z} (B L : ℝ)
    (hμ : Integrable (fun z : Z => B * (1 + |z.2|)) μ ∧ (∫ z, B * (1 + |z.2|) ∂μ) ≤ L)
    (F : ℕ → Z → ℝ) (f : Z → ℝ) (hm : ∀ n, Continuous (F n))
    (hb : ∀ n z, ‖F n z‖ ≤ B * (1 + |z.2|))
    (hf : ∀ z, ∀ᶠ n in atTop, F n z = f z) :
    (∀ n, ‖∫ z, F n z ∂μ‖ ≤ L) ∧
    Tendsto (fun n => ∫ z, F n z ∂μ) atTop (𝓝 (∫ z, f z ∂μ)) := by
  have bound := fun n => Eventually.of_forall (f := ae μ) (hb n)
  exact ⟨fun n => (norm_integral_le_of_norm_le hμ.1 (bound n)).trans hμ.2,
    tendsto_integral_of_dominated_convergence _ (fun n => (hm n).aestronglyMeasurable)
      hμ.1 bound (Eventually.of_forall fun z => tendsto_nhds_of_eventually_eq (hf z))⟩

end DufetelleMath.MathematicalFinance
