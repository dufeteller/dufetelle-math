/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.SpatialGaussianLawC3
import LSV.Interval.LinearGaussianLocalC2Budgets

/-! Adapted from LSV.Classical.WholeSpaceGaussianSpatialC3 for a normalized linear curve. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section
namespace Interval.LinearCurve
variable {T : ℝ} {hT : 0 < T}
    {μ₀ : ProbabilityMeasure (ℝ × ℝ)} (C : LinearCurve hT μ₀)

theorem timeGaussianCoefficient_contDiff_three (ε : ℝ) (hε : 0 < ε)
    (f : ℝ × (ℝ × ℝ) → ℝ) (hf : Measurable f) (t : ℝ) (ht : 0 ≤ t)
    (hi : Integrable (fun z => f (t,z)) (C.law t : Measure (ℝ × ℝ))) :
    ContDiff ℝ 3 (fun z => C.timeGaussianCoefficient ε f (t,z)) :=
  spatialGaussianConditionalWeight_contDiff_three (C.law t) (ε*(1+t))
    (mul_pos hε (by linarith)) (fun z => f (t,z))
    (hf.comp (measurable_const.prodMk measurable_id)) hi

/-- The same four actual averaged coefficients are C3 on one common set
of full temporal measure. This is qualitative regularity; the quantitative
uniform compact budget established in the preceding module is of order2. -/
theorem timeGaussianCoefficientVector_contDiff_three (H : C.Equation)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᵐt ∂compactTimeMeasure T, ∀i : Fin 4,
      ContDiff ℝ 3 (fun z => C.timeGaussianCoefficient ε (C.generatorCoefficientVector i) (t,z)) := by
  filter_upwards [C.generatorCoefficientVector_integrable_slices H,
    ae_restrict_mem measurableSet_Icc] with t hit ht
  intro i
  exact C.timeGaussianCoefficient_contDiff_three ε hε _
    (C.generatorCoefficientVector_measurable H i) t ht.1 (hit i)

end Interval.LinearCurve
end
end LSV
