/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.LinearGaussianLocalBudgets

/-! Adapted from LSV.Classical.WholeSpaceUniformCoefficientMoments for a normalized linear curve. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace LSV
noncomputable section
namespace Interval.LinearCurve
variable {T : ℝ} {hT : 0 < T}
    {μ₀ : ProbabilityMeasure (ℝ×ℝ)} (C : LinearCurve hT μ₀)

theorem generatorCoefficient_law_norm_uniform (H : C.Equation) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ t ∂compactTimeMeasure T, ∀ i : Fin 4,
      C.coefficientLawNorm (C.generatorCoefficientVector i) t ≤ M :=
  ⟨1,zero_le_one,H.norm.mono fun _ ht i => (ht i).2⟩

/-- The explicit sum used as the temporal budget is essentially bounded,
hence square integrable on the finite horizon. -/
theorem generatorLawNormSum_memLp_two (H : C.Equation)
    :
    ∃M : ℝ,0≤M ∧
      (∀ᵐt∂compactTimeMeasure T,
        (∑i : Fin 4,C.coefficientLawNorm (C.generatorCoefficientVector i) t)≤M) ∧
      MemLp (fun t=>∑i : Fin 4,C.coefficientLawNorm (C.generatorCoefficientVector i) t)
        2 (compactTimeMeasure T) := by
  obtain ⟨B,hB,hb⟩:=C.generatorCoefficient_law_norm_uniform H
  have hm : Measurable (fun t=>∑i : Fin 4,C.coefficientLawNorm (C.generatorCoefficientVector i) t):=
    Finset.measurable_sum _ (fun i _=>C.coefficientLawNorm_measurable _
      (C.generatorCoefficientVector_measurable H i))
  have hnorm : ∀ᵐt∂compactTimeMeasure T,
      ‖∑i : Fin 4,C.coefficientLawNorm (C.generatorCoefficientVector i) t‖≤4*B := by
    filter_upwards [hb] with t ht
    rw [Real.norm_of_nonneg (Finset.sum_nonneg (fun i _=>C.coefficientLawNorm_nonnegative _ t))]
    calc
      _≤∑_i : Fin 4,B:=Finset.sum_le_sum (fun i _=>ht i)
      _=4*B:=by simp
  refine ⟨4*B,by positivity,?_,?_⟩
  · filter_upwards [hnorm] with t ht
    exact (le_abs_self _).trans ht
  · exact (memLp_const (4*B)).mono hm.aestronglyMeasurable (hnorm.mono (fun t ht=>
      ht.trans_eq (Real.norm_of_nonneg (by positivity)).symm))

end Interval.LinearCurve
end
end LSV
