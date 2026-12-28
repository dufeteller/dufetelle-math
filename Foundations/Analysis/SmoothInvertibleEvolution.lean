/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-! Smooth parameter dependence of a locally invertible bounded linear equation. -/

open Filter
open scoped ContDiff Topology

set_option autoImplicit false

namespace DufetelleMath.Analysis

variable {P X Y : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The unique local solution of a smooth family of bounded linear
equations inherits the regularity of the operator and the load. -/
theorem contDiffAt_solution_of_eventually_linear_eq {n : WithTop ℕ∞} {x : P}
    (A : P → X →L[ℝ] Y) (F : P → Y) (u : P → X)
    (hA : ContDiffAt ℝ n A x) (hF : ContDiffAt ℝ n F x) (hInv : (A x).IsInvertible)
    (hEq : ∀ᶠ z in 𝓝 x, A z (u z) = F z) :
    ContDiffAt ℝ n u x := by
  have hI := hA.continuousAt.tendsto.eventually hInv.eventually_nhds
  have hAi := hInv.contDiffAt_map_inverse (n := n)
  have hSol : ContDiffAt ℝ n (fun z => (A z).inverse (F z)) x :=
    (hAi.comp x hA).clm_apply hF
  apply ContDiffAt.congr_of_eventuallyEq hSol
  filter_upwards [hI,hEq] with z hz he
  exact (hz.inverse_apply_self (u z)).symm.trans (congrArg (fun y => (A z).inverse y) he)

end DufetelleMath.Analysis
