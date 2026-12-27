/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.PositiveFactor.Scaffold.CommonLaw
import LSV.Heston.Model.PhysicalDensity

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology ContDiff BoundedContinuousFunction
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace LSV.PositiveFactor.Scaffold
noncomputable section
open LSV.Heston LSV.HestonPreparation

variable {T : ℝ} {hT : 0 < T}
  {Qn : ℕ → ProbabilityMeasure (PositivePath T)} {pn : ℕ → PositiveSpaceTime → ℝ}
  {μlog : ProbabilityMeasure (ℝ × ℝ)} {q : Icc (0 : ℝ) T → ProbabilityMeasure ℝ}

/-- The physical law is the image of the one selected log law. -/
def PositiveCommonLimit.physicalLaw (C : PositiveCommonLimit T hT Qn pn μlog q) :
    ProbabilityMeasure (PositivePath T) := C.pathLaw.map physicalPath

theorem PositiveCommonLimit.physical_positive (C : PositiveCommonLimit T hT Qn pn μlog q) :
    ∀ᵐ u ∂(C.physicalLaw : Measure (PositivePath T)), ∀ t : Icc (0 : ℝ) T, 0 < (u t).2 :=
  physicalPath_map_positive T C.pathLaw

theorem PositiveCommonLimit.physical_initial (C : PositiveCommonLimit T hT Qn pn μlog q)
    (μ : ProbabilityMeasure (ℝ × ℝ)) (hμ : μlog.map physicalState = μ) :
    C.physicalLaw.map (fun u => u ⟨0,le_rfl,hT.le⟩) = μ := by
  rw [PositiveCommonLimit.physicalLaw,physicalPath_map_eval,C.initial,hμ]

theorem PositiveCommonLimit.physical_occupation (C : PositiveCommonLimit T hT Qn pn μlog q) :
    LSV.HestonPreparation.occupation T hT.le C.physicalLaw = (positiveCylinder T).withDensity
      (fun w => ENNReal.ofReal (physicalOccupationDensity C.density w)) :=
  physicalPath_pushforward_occupation_density T hT.le C.pathLaw C.density C.measurable C.occupation

theorem PositiveCommonLimit.physical_price_marginal (C : PositiveCommonLimit T hT Qn pn μlog q)
    (t : Icc (0 : ℝ) T) :
    (planarPathMarginal T hT.le C.physicalLaw t).map Prod.fst = q t := by
  rw [planarPathMarginal_of_mem T hT.le C.physicalLaw t,PositiveCommonLimit.physicalLaw,physicalPath_map_eval]
  refine Eq.trans ?_ (C.calibrated t)
  rw [planarPathMarginal_of_mem T hT.le C.pathLaw t]
  apply Subtype.ext
  change Measure.map Prod.fst (Measure.map physicalState
    (Measure.map (fun u : PositivePath T => u t) (C.pathLaw : Measure (PositivePath T)))) = _
  rw [Measure.map_map measurable_fst physicalState.continuous.measurable]
  rfl

theorem PositiveCommonLimit.physical_integrable_of_log_weighted
    (C : PositiveCommonLimit T hT Qn pn μlog q) (f : PositiveSpaceTime → ℝ)
    (hm : Measurable f) (hi : Integrable (fun w => f (spaceTimeExp w)*C.density w) (positiveCylinder T)) :
    Integrable f (LSV.HestonPreparation.occupation T hT.le C.physicalLaw) := by
  unfold LSV.HestonPreparation.occupation
  rw [PositiveCommonLimit.physicalLaw,physicalPath_occupation_map T hT.le C.pathLaw,C.occupation]
  apply (integrable_map_measure hm.aestronglyMeasurable spaceTimeExp_measurable.aemeasurable).2
  rw [integrable_withDensity_iff C.measurable.ennreal_ofReal
    (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  simpa only [Function.comp_apply,ENNReal.toReal_ofReal (C.nonnegative _)] using hi

theorem PositiveCommonLimit.physical_exp_moment (C : PositiveCommonLimit T hT Qn pn μlog q)
    (t : Icc (0 : ℝ) T) (m : ℝ) (hi : Integrable Real.exp (q t : Measure ℝ))
    (he : (∫ x, Real.exp x ∂(q t : Measure ℝ)) = m) :
    Integrable (fun u => Real.exp (u t).1) (C.physicalLaw : Measure (PositivePath T)) ∧
      (∫ u, Real.exp (u t).1 ∂(C.physicalLaw : Measure (PositivePath T))) = m := by
  let X := fun u : PositivePath T => (u t).1
  have hX : Measurable X := measurable_fst.comp (ContinuousMap.measurable_eval _)
  have h := congrArg (fun q' : ProbabilityMeasure ℝ => (q' : Measure ℝ)) (C.physical_price_marginal t)
  rw [planarPathMarginal_of_mem T hT.le C.physicalLaw t] at h
  change Measure.map Prod.fst ((C.physicalLaw : Measure (PositivePath T)).map (fun u => u t)) = _ at h
  rw [Measure.map_map measurable_fst (ContinuousMap.measurable_eval t)] at h
  change (C.physicalLaw : Measure (PositivePath T)).map X = (q t : Measure ℝ) at h
  refine ⟨(integrable_map_measure Real.continuous_exp.aestronglyMeasurable hX.aemeasurable).1 (h ▸ hi),?_⟩
  change (∫ u,Real.exp (X u) ∂(C.physicalLaw : Measure (PositivePath T))) = _
  rw [← integral_map_of_stronglyMeasurable hX Real.continuous_exp.stronglyMeasurable,h]
  exact he

end
end LSV.PositiveFactor.Scaffold
