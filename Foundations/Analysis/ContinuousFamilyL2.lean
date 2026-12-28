/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.MeasureTheory.Function.L2Space

/-! Composition with a continuous family of maps of uniform linear growth. -/

open Filter MeasureTheory

set_option autoImplicit false
set_option Elab.async false

namespace DufetelleMath.Analysis

/-- Only joint continuity of evaluation is required. This covers multiplier
families that are continuous on each vector of a Banach space. -/
theorem exists_continuousFamily_L2_apply {α T E F : Type*} [MeasurableSpace α] {μ : Measure α}
    [TopologicalSpace T] [NormedAddCommGroup E] [NormedAddCommGroup F] {θ : α → T}
    (hθ : StronglyMeasurable θ) (g : T → E → F) (hg : Continuous (Function.uncurry g))
    {K : ℝ} (hb : ∀ t x, ‖g t x‖ ≤ K * ‖x‖) (u : Lp E 2 μ) :
    ∃ z : Lp F 2 μ, ‖z‖ ≤ K * ‖u‖ ∧ ∀ᵐ t ∂μ, z t = g (θ t) (u t) := by
  let f := fun t => g (θ t) (u t)
  have hf : StronglyMeasurable f :=
    hg.comp_stronglyMeasurable (hθ.prodMk (Lp.stronglyMeasurable u))
  have hl : MemLp f 2 μ :=
    ((Lp.memLp u).norm.const_mul K).mono' hf.aestronglyMeasurable (ae_of_all _ fun t => hb _ _)
  let z := hl.toLp f
  have he : z =ᵐ[μ] f := hl.coeFn_toLp
  refine ⟨z,Lp.norm_le_mul_norm_of_ae_le_mul ?_,he⟩
  exact he.mono fun t ht => (congrArg norm ht).le.trans (hb _ _)

end DufetelleMath.Analysis
