/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMarketCoefficientIntegrals

/-! Bounded measurable multipliers in the perturbed physical generator. -/

open MeasureTheory

set_option autoImplicit false
set_option Elab.async false

namespace DufetelleMath.MathematicalFinance

variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {f g : Ω → ℝ}

/-- The bound is pointwise and does not depend on a probability law. -/
def IsCIRBoundedMultiplier (f : Ω → ℝ) : Prop :=
  Measurable f ∧ ∃ M : ℝ, 0 ≤ M ∧ ∀ z, ‖f z‖ ≤ M

theorem IsCIRBoundedMultiplier.const (a : ℝ) : IsCIRBoundedMultiplier (fun _ : Ω => a) :=
  ⟨measurable_const,‖a‖,norm_nonneg _,fun _ => le_rfl⟩

theorem IsCIRBoundedMultiplier.comp (hf : IsCIRBoundedMultiplier f) {u : Ω' → Ω} (hu : Measurable u) :
    IsCIRBoundedMultiplier (fun z => f (u z)) :=
  hf.2.elim fun M hM => ⟨hf.1.comp hu,M,hM.1,fun z => hM.2 (u z)⟩

theorem IsCIRBoundedMultiplier.add (hf : IsCIRBoundedMultiplier f) (hg : IsCIRBoundedMultiplier g) :
    IsCIRBoundedMultiplier (fun z => f z + g z) := by
  obtain ⟨mf,A,hA,hf⟩ := hf
  obtain ⟨mg,B,hB,hg⟩ := hg
  exact ⟨mf.add mg,A+B,add_nonneg hA hB,fun z =>
    (norm_add_le _ _).trans (add_le_add (hf z) (hg z))⟩

theorem IsCIRBoundedMultiplier.mul (hf : IsCIRBoundedMultiplier f) (hg : IsCIRBoundedMultiplier g) :
    IsCIRBoundedMultiplier (fun z => f z * g z) := by
  obtain ⟨mf,A,hA,hf⟩ := hf
  obtain ⟨mg,B,hB,hg⟩ := hg
  exact ⟨mf.mul mg,A*B,mul_nonneg hA hB,fun z =>
    (norm_mul_le _ _).trans (mul_le_mul (hf z) (hg z) (norm_nonneg _) hA)⟩

theorem IsCIRBoundedMultiplier.sqrt (hf : IsCIRBoundedMultiplier f) :
    IsCIRBoundedMultiplier (fun z => Real.sqrt (f z)) := by
  obtain ⟨mf,A,_,hf⟩ := hf
  refine ⟨mf.sqrt,Real.sqrt A,Real.sqrt_nonneg _,fun z => ?_⟩
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact Real.sqrt_le_sqrt ((le_abs_self _).trans (hf z))

theorem IsCIRBoundedMultiplier.integrable_mul {μ : Measure Ω} (hf : IsCIRBoundedMultiplier f)
    (hg : Integrable g μ) : Integrable (fun z => f z * g z) μ :=
  hf.2.elim fun M hM => hg.bdd_mul (c := M) hf.1.aestronglyMeasurable (ae_of_all _ hM.2)

theorem IsCIRBoundedMultiplier.mul_integrable {μ : Measure Ω} (hf : IsCIRBoundedMultiplier f)
    (hg : Integrable g μ) : Integrable (fun z => g z * f z) μ :=
  hf.2.elim fun M hM => hg.mul_bdd (c := M) hf.1.aestronglyMeasurable (ae_of_all _ hM.2)

end DufetelleMath.MathematicalFinance
