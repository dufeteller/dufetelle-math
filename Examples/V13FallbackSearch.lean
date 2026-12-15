import Foundations.Analysis.DenseResidualSearch
import Foundations.Analysis.RationalMomentPicard

/-! Kernel-checked examples of exact finite computations in §52. -/

set_option autoImplicit false

namespace DufetelleMath.Examples.V13FallbackSearch

open DufetelleMath.Analysis

/-- Only trial 2 passes once the upper bounds are refined to stage 2. -/
def sampleUpper (trial stage : ℕ) : ℚ :=
  if trial = 2 ∧ 2 ≤ stage then 1/8 else 1/4

theorem accepted_after_refinement : finiteResidualSearch sampleUpper (1/4) 2 = true := by
  decide +kernel

theorem rejects_unavailable_trial : finiteResidualSearch sampleUpper (1/4) 1 = false := by
  decide +kernel

theorem rejects_equality : finiteResidualSearch sampleUpper (1/8) 2 = false := by
  decide +kernel

theorem primitive_of_affine : evalRationalCoefficients
    (primitiveCoefficients (Fin.cases (2:ℚ) (fun _ : Fin 1 => 3))) 1 = 7/2 := by
  decide +kernel

end DufetelleMath.Examples.V13FallbackSearch
