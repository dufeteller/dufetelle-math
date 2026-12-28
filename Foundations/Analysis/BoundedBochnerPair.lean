/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Combining two Bochner fields into a product-valued field. -/

open Filter MeasureTheory
open scoped ContDiff ENNReal

set_option autoImplicit false

namespace DufetelleMath.Analysis

variable {α X Y : Type*} [MeasurableSpace α] {μ : Measure α}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The two component fields of a Bochner pair. -/
noncomputable def bochnerPair (u : Lp X p μ) (v : Lp Y p μ) : Lp (X × Y) p μ :=
  (ContinuousLinearMap.inl ℝ X Y).compLpL p μ u+(ContinuousLinearMap.inr ℝ X Y).compLpL p μ v

theorem bochnerPair_ae (u : Lp X p μ) (v : Lp Y p μ) :
    bochnerPair u v =ᵐ[μ] fun x => (u x,v x) := by
  let I := ContinuousLinearMap.inl ℝ X Y
  let J := ContinuousLinearMap.inr ℝ X Y
  filter_upwards [Lp.coeFn_add (I.compLpL p μ u) (J.compLpL p μ v),
    I.coeFn_compLpL u,J.coeFn_compLpL v] with x h₀ h₁ h₂
  change (I.compLpL p μ u+J.compLpL p μ v : Lp (X × Y) p μ) x = _
  rw [h₀,Pi.add_apply,h₁,h₂]
  change (u x,0)+(0,v x) = (u x,v x)
  simp

omit [Fact (1 ≤ p)] in
/-- The constant bounded Bochner class, for any measure. -/
noncomputable def boundedBochnerConstant (μ : Measure α) (x : X) : Lp X ⊤ μ :=
  (memLp_top_of_bound (f := fun _ : α => x) aestronglyMeasurable_const ‖x‖ (ae_of_all μ fun _ => le_rfl)).toLp _

omit [Fact (1 ≤ p)] [NormedSpace ℝ X] in
theorem boundedBochnerConstant_ae (μ : Measure α) (x : X) :
    boundedBochnerConstant μ x =ᵐ[μ] (fun _ => x) :=
  MemLp.coeFn_toLp _

/-- Pairing fields preserves their smooth dependence on a parameter. -/
theorem contDiffAt_bochnerPair {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {u : P → Lp X p μ} {v : P → Lp Y p μ} {n : ℕ∞ω} {d : P}
    (hu : ContDiffAt ℝ n u d) (hv : ContDiffAt ℝ n v d) :
    ContDiffAt ℝ n (fun t => bochnerPair (u t) (v t)) d :=
  (((ContinuousLinearMap.inl ℝ X Y).compLpL p μ).contDiff.contDiffAt.comp d hu).add
    (((ContinuousLinearMap.inr ℝ X Y).compLpL p μ).contDiff.contDiffAt.comp d hv)

end DufetelleMath.Analysis
