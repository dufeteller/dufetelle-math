/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.BoundedBochnerPair
import Foundations.Analysis.BoundedBochnerOperatorFamily
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! Essential-norm budgets for paired coefficient jets. -/

open Filter MeasureTheory
open scoped ContDiff ENNReal

set_option autoImplicit false

namespace DufetelleMath.Analysis

variable {α X Y : Type*} [MeasurableSpace α] {μ : Measure α}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The product norm of bounded Bochner fields is bounded by the maximum
of the separate essential bounds. -/
theorem norm_bochnerPair_top_le (u : Lp X ⊤ μ) (v : Lp Y ⊤ μ) :
    ‖bochnerPair u v‖ ≤ max ‖u‖ ‖v‖ := by
  let w := bochnerPair u v
  have hK : 0 ≤ max ‖u‖ ‖v‖ := (norm_nonneg u).trans (le_max_left _ _)
  change ‖w‖ ≤ _
  rw [Lp.norm_def,eLpNorm_exponent_top (Lp.aestronglyMeasurable w),← ENNReal.toReal_ofReal hK]
  apply ENNReal.toReal_mono ENNReal.ofReal_ne_top
  apply eLpNormEssSup_le_of_ae_bound
  filter_upwards [bochnerPair_ae u v,ae_norm_le_boundedBochnerClass u,ae_norm_le_boundedBochnerClass v]
    with t ht hu hv
  change w t = _ at ht
  rw [ht,Prod.norm_def]
  exact max_le_max hu hv

/-- Pairing bounded Bochner coefficient paths commutes with finite price
jets and therefore preserves their common essential bounds. -/
theorem iteratedDeriv_bochnerPair_top {u : ℝ → Lp X ⊤ μ} {v : ℝ → Lp Y ⊤ μ}
    {d : ℝ} {n : ℕ} (hu : ContDiffAt ℝ n u d) (hv : ContDiffAt ℝ n v d) :
    iteratedDeriv n (fun t => bochnerPair (u t) (v t)) d =
      bochnerPair (iteratedDeriv n u d) (iteratedDeriv n v d) := by
  let I := (ContinuousLinearMap.inl ℝ X Y).compLpL ⊤ μ
  let J := (ContinuousLinearMap.inr ℝ X Y).compLpL ⊤ μ
  have hi : ContDiffAt ℝ n ((I : Lp X ⊤ μ → Lp (X × Y) ⊤ μ) ∘ u) d :=
    I.contDiff.contDiffAt.comp d hu
  have hj : ContDiffAt ℝ n ((J : Lp Y ⊤ μ → Lp (X × Y) ⊤ μ) ∘ v) d :=
    J.contDiff.contDiffAt.comp d hv
  change iteratedDeriv n ((I ∘ u)+(J ∘ v)) d = _
  rw [iteratedDeriv_add hi hj]
  simp only [iteratedDeriv_eq_iteratedFDeriv]
  rw [I.iteratedFDeriv_comp_left hu (show (n : ℕ∞ω) ≤ n from le_rfl),
    J.iteratedFDeriv_comp_left hv (show (n : ℕ∞ω) ≤ n from le_rfl)]
  rfl

end DufetelleMath.Analysis
