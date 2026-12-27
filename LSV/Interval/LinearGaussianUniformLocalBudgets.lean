/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.LinearUniformCoefficientMoments

/-! Adapted from LSV.Classical.WholeSpaceGaussianUniformLocalBudgets for a normalized linear curve. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ContDiff BigOperators
set_option autoImplicit false
namespace LSV
noncomputable section
namespace Interval.LinearCurve
variable {T : ℝ} {hT : 0 < T}
    {μ₀ : ProbabilityMeasure (ℝ×ℝ)} (C : LinearCurve hT μ₀)

/-- Uniform-in-time local bounds for the values and actual Fréchet
derivatives of all four regularised coefficients in the normalized linear equation. The slice bound comes from the time change. -/
theorem timeGaussianCoefficients_uniform_local_C1_budget (H : C.Equation)
    (ε : ℝ) (hε : 0<ε) (S : Set (ℝ×ℝ)) (hS : IsCompact S) :
    ∃B : ℝ,0≤B ∧ ∀ᵐt∂compactTimeMeasure T,∀i : Fin 4,∀z∈S,
      ‖C.timeGaussianCoefficient ε (C.generatorCoefficientVector i) (t,z)‖≤B ∧
      ‖fderiv ℝ (fun y=>C.timeGaussianCoefficient ε (C.generatorCoefficientVector i) (t,y)) z‖≤B := by
  obtain ⟨M,hM,hm⟩:=C.generatorCoefficient_law_norm_uniform H
  have h (i : Fin 4):=C.timeGaussianCoefficient_local_C1_budget ε hε S hS
    (C.generatorCoefficientVector i) (C.generatorCoefficientVector_measurable H i)
    (C.generatorCoefficientVector_integrable_occupation H i)
  choose B hB hb using (fun i=>(h i).2)
  let K:=∑i : Fin 4,B i
  have hK : 0≤K:=Finset.sum_nonneg (fun i _=>hB i)
  have hBK (i : Fin 4) : B i≤K:=
    Finset.single_le_sum (fun j _=>hB j) (Finset.mem_univ i)
  refine ⟨K*M,mul_nonneg hK hM,?_⟩
  have hall := Filter.eventually_all.mpr hb
  filter_upwards [hall,hm] with t ht hmt
  intro i z hz
  have hc:=mul_le_mul (hBK i) (hmt i)
    (C.coefficientLawNorm_nonnegative _ t) hK
  exact ⟨((ht i z hz).1).trans hc,((ht i z hz).2).trans hc⟩

end Interval.LinearCurve
end
end LSV
