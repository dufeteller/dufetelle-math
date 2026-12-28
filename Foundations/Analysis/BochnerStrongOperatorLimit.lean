/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.BochnerSquareDominatedConvergence

/-! Strong operator limits after applying a family to a fixed Bochner field. -/

open Filter MeasureTheory
open scoped ENNReal Topology

set_option autoImplicit false

namespace DufetelleMath.Analysis

/-- Locally norm-bounded operators converge strongly on the Bochner lift
of any fixed square-integrable input if they converge at every vector. -/
theorem tendsto_compLpL_of_pointwise {α ι X Y : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {l : Filter ι} [IsCountablyGenerated l]
    (A : ι → X →L[ℝ] Y) (A₀ : X →L[ℝ] Y) (u : Lp X 2 μ)
    {C : ℝ} (hB : ∀ᶠ i in l, ‖A i‖ ≤ C)
    (h : ∀ x, Tendsto (fun i => A i x) l (𝓝 (A₀ x))) :
    Tendsto (fun i => (A i).compLpL 2 μ u) l (𝓝 (A₀.compLpL 2 μ u)) := by
  let d := C+‖A₀‖
  have hI : Integrable (fun x => d^2*‖u x‖^2) μ :=
    ((Lp.memLp u).norm.integrable_sq).const_mul _
  refine tendsto_Lp_two_of_dominated_convergence _ _ (fun i x => A i (u x)) _
    (fun i => ((A i).coeFn_compLpL u).symm) hI ?_ ?_
  · filter_upwards [hB] with i hi
    filter_upwards [A₀.coeFn_compLpL u] with x hx
    rw [hx,← mul_pow]
    apply pow_le_pow_left₀ (norm_nonneg _) _ 2
    rw [add_mul]
    exact (norm_sub_le _ _).trans (add_le_add (((A i).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right hi (norm_nonneg _))) (A₀.le_opNorm _))
  · filter_upwards [A₀.coeFn_compLpL u] with x hx
    rw [hx]
    exact h (u x)

end DufetelleMath.Analysis
