/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.BoundedBochnerPair
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! Essential-norm budgets for bounded affine coefficient paths. -/

open Filter MeasureTheory
open scoped ContDiff ENNReal

set_option autoImplicit false

namespace DufetelleMath.Analysis

variable {α X Y : Type*} [MeasurableSpace α] {μ : Measure α}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

omit [NormedSpace ℝ Y] in
/-- The norm of a constant bounded Bochner field is bounded by the value
norm, including on a degenerate time interval. -/
theorem norm_boundedBochnerConstant_le (v : Y) : ‖boundedBochnerConstant μ v‖ ≤ ‖v‖ := by
  let u := boundedBochnerConstant μ v
  change ‖u‖ ≤ ‖v‖
  rw [Lp.norm_def,eLpNorm_exponent_top (Lp.aestronglyMeasurable u),← ENNReal.toReal_ofReal (norm_nonneg v)]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top (eLpNormEssSup_le_of_ae_bound
    ((boundedBochnerConstant_ae μ v).mono fun _ ht => ht.symm ▸ le_rfl))

private theorem iteratedDeriv_linearBochner (L : X →L[ℝ] Y) {b : ℝ → Lp X ⊤ μ} {n : ℕ} {d : ℝ}
    (hb : ContDiffAt ℝ n b d) :
    iteratedDeriv n (fun t => L.compLpL ⊤ μ (b t)) d = L.compLpL ⊤ μ (iteratedDeriv n b d) := by
  let U := L.compLpL ⊤ μ
  change iteratedDeriv n (U ∘ b) d = _
  simp only [iteratedDeriv_eq_iteratedFDeriv]
  rw [U.iteratedFDeriv_comp_left hb (show (n : ℕ∞ω) ≤ n from le_rfl)]
  rfl

/-- A fixed constant and a linear coefficient map give a bounded jet
with a budget depending on the input jet and the spatial operator norm. -/
theorem norm_iteratedDeriv_affineBochner_le (L : X →L[ℝ] Y) (y₀ : Y)
    {b : ℝ → Lp X ⊤ μ} {n : ℕ} {d : ℝ} (hb : ContDiffAt ℝ n b d) :
    ‖iteratedDeriv n (fun t => boundedBochnerConstant μ y₀+L.compLpL ⊤ μ (b t)) d‖ ≤
      ‖y₀‖+‖L‖*‖iteratedDeriv n b d‖ := by
  let U := L.compLpL ⊤ μ
  let f (t : ℝ) := U (b t)
  let c (_ : ℝ) := boundedBochnerConstant μ y₀
  have hf : ContDiffAt ℝ n f d := U.contDiff.contDiffAt.comp d hb
  have hc : ‖iteratedDeriv n c d‖ ≤ ‖y₀‖ := by
    change ‖iteratedDeriv n (fun _ : ℝ => boundedBochnerConstant μ y₀) d‖ ≤ _
    cases n with
    | zero => exact norm_boundedBochnerConstant_le y₀
    | succ n => simp [iteratedDeriv_const]
  have he : ‖iteratedDeriv n f d‖ ≤ ‖L‖*‖iteratedDeriv n b d‖ := by
    change ‖iteratedDeriv n (fun t => L.compLpL ⊤ μ (b t)) d‖ ≤ _
    rw [iteratedDeriv_linearBochner L hb]
    exact ((L.compLpL ⊤ μ).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right L.norm_compLpL_le (norm_nonneg _))
  change ‖iteratedDeriv n (c+f) d‖ ≤ _
  rw [iteratedDeriv_add contDiffAt_const hf]
  exact (norm_add_le _ _).trans (add_le_add hc he)

end DufetelleMath.Analysis
