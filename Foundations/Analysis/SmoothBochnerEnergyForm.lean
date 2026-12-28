/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.BochnerEnergyFormClass

/-! A bundled smooth energy form on the product of bounded coefficient fields. -/

open MeasureTheory
open scoped ContDiff ENNReal

set_option autoImplicit false

namespace DufetelleMath.Analysis

variable {α R S X Y : Type*} [MeasurableSpace α] {μ : Measure α}
  [NormedAddCommGroup R] [NormedSpace ℝ R] [NormedAddCommGroup S] [NormedSpace ℝ S]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The lifted form on the full product of its coefficient fields, with
its smoothness as part of the construction. -/
noncomputable def smoothBochnerEnergyForm (pair : X →L[ℝ] X →L[ℝ] Y) (F : R →L[ℝ] X)
    (L M Q : S →L[ℝ] X) (x₀ y₀ g₀ s₀ : X) :
    {f : (Lp R ⊤ μ × Lp S ⊤ μ × Lp S ⊤ μ × Lp S ⊤ μ) → Lp Y ⊤ μ // ContDiff ℝ ⊤ f} := by
  refine ⟨fun x => bochnerEnergyFormClass pair F L M Q x₀ y₀ g₀ s₀ x.1 x.2.1 x.2.2.1 x.2.2.2,?_⟩
  rw [contDiff_iff_contDiffAt]
  intro t
  exact contDiffAt_bochnerEnergyFormClass pair F L M Q x₀ y₀ g₀ s₀
    contDiffAt_fst contDiffAt_snd.fst contDiffAt_snd.snd.fst contDiffAt_snd.snd.snd

end DufetelleMath.Analysis
