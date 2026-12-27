/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.SpatialGaussianQuotientC3Bounds
import LSV.Interval.LinearGaussianSpatialC3

/-! Adapted from LSV.Classical.WholeSpaceGaussianLocalC3Budgets for a normalized linear curve. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ContDiff BigOperators NNReal
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace LSV
noncomputable section
namespace Interval.LinearCurve
variable {T : ℝ} {hT : 0 < T}
    {μ₀ : ProbabilityMeasure (ℝ × ℝ)} (C : LinearCurve hT μ₀)

/-- All six actual jets, including the three Hessian entries, have a true
first-derivative bound linear in the original weight's slice L1 norm.
The temporal L1 budget is derived from occupation integrability. -/
theorem timeGaussianCoefficient_local_C3_budget (ε : ℝ) (hε : 0 < ε)
    (S : Set (ℝ × ℝ)) (hS : IsCompact S)
    (f : ℝ × (ℝ × ℝ) → ℝ) (hf : Measurable f)
    (hi : Integrable f ((compactTimeMeasure T) ⊗ₘ narrowContinuousKernel C.law C.continuous)) :
    Integrable (C.coefficientLawNorm f) (compactTimeMeasure T) ∧
      ∃B : ℝ, 0 ≤ B ∧ ∀ᵐt ∂compactTimeMeasure T, ∀j : Fin 6, ∀z ∈ S,
        ‖spatialTestJet (fun y => C.timeGaussianCoefficient ε f (t,y)) j z‖ ≤
          B*C.coefficientLawNorm f t ∧
        ‖fderiv ℝ (spatialTestJet (fun y => C.timeGaussianCoefficient ε f (t,y)) j) z‖ ≤
          B*C.coefficientLawNorm f t := by
  obtain ⟨c, hc, hcb⟩ := C.timeGaussianDensity_uniform_compact_lower ε hε S hS
  obtain ⟨B, hB, hb⟩ := spatialGaussianConditionalWeight_uniform_C3_bound ε (ε*(1+T)) hε c hc
  refine ⟨C.coefficientLawNorm_integrable f hi, B, hB, ?_⟩
  filter_upwards [hi.ae_of_compProd, ae_restrict_mem measurableSet_Icc] with t hit ht
  intro j z hz
  exact hb (C.law t) (ε*(1+t)) ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
    (fun y => f (t,y)) (hf.comp (measurable_const.prodMk measurable_id)) hit z (hcb t ht z hz) j

/-- A common uniform-in-time compact C3 budget for the four actual
Gaussian-averaged LSV coefficients. Differentiating the xx, xy and yy jets
really gives the order-three derivatives of those same coefficients.
The normalized bound suffices. No initial price moment or
spatial derivative of an original coefficient is added. -/
theorem timeGaussianCoefficients_uniform_local_C3_budget (H : C.Equation)
    (ε : ℝ) (hε : 0 < ε) (S : Set (ℝ × ℝ)) (hS : IsCompact S) :
    ∃B : ℝ, 0 ≤ B ∧ ∀ᵐt ∂compactTimeMeasure T, ∀i : Fin 4, ∀j : Fin 6, ∀z ∈ S,
      ‖spatialTestJet (fun y => C.timeGaussianCoefficient ε (C.generatorCoefficientVector i) (t,y)) j z‖ ≤ B ∧
      ‖fderiv ℝ (spatialTestJet
        (fun y => C.timeGaussianCoefficient ε (C.generatorCoefficientVector i) (t,y)) j) z‖ ≤ B := by
  obtain ⟨M, hM, hm⟩ := C.generatorCoefficient_law_norm_uniform H
  have h (i : Fin 4) := C.timeGaussianCoefficient_local_C3_budget ε hε S hS
    (C.generatorCoefficientVector i) (C.generatorCoefficientVector_measurable H i)
    (C.generatorCoefficientVector_integrable_occupation H i)
  choose B hB hb using (fun i => (h i).2)
  let K := ∑i : Fin 4, B i
  have hK : 0 ≤ K := Finset.sum_nonneg (fun i _ => hB i)
  have hBK (i : Fin 4) : B i ≤ K :=
    Finset.single_le_sum (fun j _ => hB j) (Finset.mem_univ i)
  refine ⟨K*M, mul_nonneg hK hM, ?_⟩
  have hall := Filter.eventually_all.mpr hb
  filter_upwards [hall, hm] with t ht hmt
  intro i j z hz
  have hc := mul_le_mul (hBK i) (hmt i) (C.coefficientLawNorm_nonnegative _ t) hK
  exact ⟨((ht i j z hz).1).trans hc, ((ht i j z hz).2).trans hc⟩

/-- The preceding true third-derivative budget supplies one spatial
Lipschitz constant for all Hessian entries, uniformly in almost every
time on any compact convex set. No Hessian modulus is assumed. -/
theorem timeGaussianCoefficients_uniform_local_jet_lipschitz (H : C.Equation)
    (ε : ℝ) (hε : 0 < ε) (S : Set (ℝ × ℝ)) (hS : IsCompact S) (hSc : Convex ℝ S) :
    ∃B : ℝ≥0, ∀ᵐt ∂compactTimeMeasure T, ∀i : Fin 4, ∀j : Fin 6,
      LipschitzOnWith B (spatialTestJet
        (fun y => C.timeGaussianCoefficient ε (C.generatorCoefficientVector i) (t,y)) j) S := by
  obtain ⟨B, hB, hb⟩ := C.timeGaussianCoefficients_uniform_local_C3_budget H  ε hε S hS
  refine ⟨⟨B, hB⟩, ?_⟩
  filter_upwards [hb, C.timeGaussianCoefficientVector_contDiff_three H ε hε] with t ht hr
  intro i j
  apply Convex.lipschitzOnWith_of_nnnorm_fderiv_le
    (fun z _ => (spatialTestJet_contDiff_one_of_contDiff_three _ (hr i) j).differentiable
      (by norm_num) z) _ hSc
  intro z hz
  exact (ht i j z hz).2

end Interval.LinearCurve
end
end LSV
