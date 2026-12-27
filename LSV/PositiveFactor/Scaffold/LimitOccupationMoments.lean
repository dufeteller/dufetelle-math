/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.PositiveFactor.Scaffold.LimitMoments

/-! Transfer the actual selected law's every-time moments to its density. -/
open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace LSV.PositiveFactor.Scaffold
noncomputable section
open LSV.Heston
variable {T : ℝ} {hT : 0 < T}
  {Qn : ℕ → ProbabilityMeasure (PositivePath T)} {pn : ℕ → PositiveSpaceTime → ℝ}
  {μlog : ProbabilityMeasure (ℝ × ℝ)} {q : Icc (0 : ℝ) T → ProbabilityMeasure ℝ}
/-- The density and path marginals are from the same common extraction. -/
theorem positive_limit_exp_integrable (C : PositiveCommonLimit T hT Qn pn μlog q)
    (a B : ℝ)
    (hm : ∀ t : Icc (0 : ℝ) T,
      let μ := planarPathMarginal T hT.le C.pathLaw t
      Integrable (fun z : ℝ × ℝ => Real.exp (a*z.2)) (μ : Measure (ℝ × ℝ)) ∧
      (∫ z, Real.exp (a*z.2) ∂(μ : Measure (ℝ × ℝ))) ≤ B) :
    Integrable (fun w => Real.exp (a*w.2.2)*C.density w)
      ((compactTimeMeasure T).prod (volume : Measure (ℝ×ℝ))) := by
  let f := fun w : ℝ×(ℝ×ℝ) => Real.exp (a*w.2.2)*C.density w
  have hf : Measurable f := (by fun_prop : Measurable (fun w : ℝ×(ℝ×ℝ) => Real.exp (a*w.2.2))).mul C.measurable

  have hs : ∀ᵐ t ∂compactTimeMeasure T,
      Integrable (fun z => f (t,z)) volume ∧ (∫ z, ‖f (t,z)‖) ≤ B := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := 0) (b := T)),
      C.density_slices] with t ht he
    have hh := hm ⟨t,ht⟩
    dsimp only at hh
    have he' : (planarPathMarginal T hT.le C.pathLaw ((⟨t,ht⟩ : Icc (0:ℝ) T) : ℝ) : Measure (ℝ×ℝ)) =
        volume.withDensity (fun z => ENNReal.ofReal (C.density (t,z))) := he
    rw [he'] at hh
    have hx : Measurable (fun z => C.density (t,z)) := C.measurable.comp (measurable_const.prodMk measurable_id)
    have hfi := hh.1
    rw [integrable_withDensity_iff hx.ennreal_ofReal (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))] at hfi
    have eq (z : ℝ×ℝ) : ‖f (t,z)‖ = C.density (t,z)*Real.exp (a*z.2) := by
      exact (Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (C.nonnegative _))).trans (mul_comm _ _)
    refine ⟨?_,?_⟩
    · simpa only [ENNReal.toReal_ofReal (C.nonnegative _), f, mul_comm] using hfi
    · have hJ := hh.2
      rw [integral_withDensity_ofReal _ _ hx.aemeasurable (ae_of_all _ (fun z => C.nonnegative (t,z)))] at hJ
      simpa only [eq] using hJ
  apply (integrable_prod_iff hf.aestronglyMeasurable).2
  refine ⟨hs.mono (fun _ ht => ht.1), (integrable_const B).mono' hf.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable ?_⟩
  filter_upwards [hs] with t ht
  rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
  exact ht.2


/-- Use only the moment bound already available from the full approximating family. -/
theorem positive_limit_exp_integrable_of_uniform (C : PositiveCommonLimit T hT Qn pn μlog q)
    (a B : ℝ) (hB : 0 ≤ B)
    (hm : ∀ n (t : Icc (0 : ℝ) T),
      let μ := planarPathMarginal T hT.le (Qn n) t
      Integrable (fun z : ℝ × ℝ => Real.exp (a*z.2)) (μ : Measure (ℝ × ℝ)) ∧
      (∫ z, Real.exp (a*z.2) ∂(μ : Measure (ℝ × ℝ))) ≤ B) :
    Integrable (fun w => Real.exp (a*w.2.2)*C.density w) (positiveCylinder T) :=
  positive_limit_exp_integrable C a B (positive_common_limit_moment C a B hB hm)

end
end LSV.PositiveFactor.Scaffold
