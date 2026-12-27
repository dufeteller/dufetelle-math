/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Heston.Model.MartingaleProblem
import LSV.Heston.Approximation.ScalarMarginal
import LSV.Heston.Model.PriceMartingale

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV.Heston

noncomputable section

open HestonPreparation CommonDensityPathLimit

variable {A : LocalVariance} {P : CIRParameters} {μ : ProbabilityMeasure (ℝ × ℝ)}
  {hpos : ∀ᵐ z ∂(μ : Measure (ℝ × ℝ)), 0 < z.2}
  {hprice : Integrable (fun z : ℝ × ℝ => Real.exp z.1) (μ : Measure (ℝ × ℝ))}

theorem CommonDensityPathLimit.physical_price_marginal
    (C : CommonDensityPathLimit A P μ hpos hprice) (t : Icc (0 : ℝ) A.T) :
    (planarPathMarginal A.T A.T_pos.le C.physicalLaw t).map Prod.fst =
      scalarPathMarginal A.T A.T_pos.le C.scalarPathLaw t := by
  rw [planarPathMarginal_of_mem A.T A.T_pos.le C.physicalLaw t,
    physicalLaw, physicalPath_map_eval]
  refine Eq.trans ?_ (C.calibrated t)
  rw [planarPathMarginal_of_mem A.T A.T_pos.le C.pathLaw t]
  apply Subtype.ext
  change Measure.map Prod.fst (Measure.map physicalState
      (Measure.map (fun u : Path A.T => u t) (C.pathLaw : Measure (Path A.T)))) = _
  rw [Measure.map_map measurable_fst physicalState.continuous.measurable]
  rfl

theorem CommonDensityPathLimit.physical_exp_moment
    (C : CommonDensityPathLimit A P μ hpos hprice) (t : Icc (0 : ℝ) A.T) :
    Integrable (fun u : Path A.T => Real.exp (u t).1) (C.physicalLaw : Measure (Path A.T)) ∧
    (∫ u : Path A.T, Real.exp (u t).1 ∂(C.physicalLaw : Measure (Path A.T))) =
      ∫ z : ℝ × ℝ, Real.exp z.1 ∂(μ : Measure (ℝ × ℝ)) := by
  let X := fun u : Path A.T => (u t).1
  have hX : Measurable X := measurable_fst.comp (ContinuousMap.measurable_eval _)
  have he := congrArg (fun q : ProbabilityMeasure ℝ => (q : Measure ℝ)) (C.physical_price_marginal t)
  rw [planarPathMarginal_of_mem A.T A.T_pos.le C.physicalLaw t] at he
  change Measure.map Prod.fst ((C.physicalLaw : Measure (Path A.T)).map (fun u => u t)) = _ at he
  rw [Measure.map_map measurable_fst (ContinuousMap.measurable_eval t)] at he
  change (C.physicalLaw : Measure (Path A.T)).map X =
    (scalarPathMarginal A.T A.T_pos.le C.scalarPathLaw t : Measure ℝ) at he
  have hm := C.price_expectation t
  refine ⟨(integrable_map_measure Real.continuous_exp.aestronglyMeasurable hX.aemeasurable).1
    (he ▸ hm.1), ?_⟩
  change (∫ u, Real.exp (X u) ∂(C.physicalLaw : Measure (Path A.T))) = _
  rw [← integral_map_of_stronglyMeasurable hX Real.continuous_exp.stronglyMeasurable, he]
  exact hm.2

/-- Calibration is exact at every time. The exponential price is a true
martingale on the same physical law and its completed natural filtration. -/
theorem exact_calibration_and_price_martingale
    (C : CommonDensityPathLimit A P μ hpos hprice) (L : PhysicalFluxLimits C) :
    (∀ t : Icc (0 : ℝ) A.T,
      (planarPathMarginal A.T A.T_pos.le C.physicalLaw t).map Prod.fst =
        scalarPathMarginal A.T A.T_pos.le C.scalarPathLaw t) ∧
    Martingale (fun t (u : Path A.T) => Real.exp (u t).1)
      (completedNatural A.T C.physicalLaw) (C.physicalLaw : Measure (Path A.T)) := by
  refine ⟨C.physical_price_marginal, ?_⟩
  let d := regularized_coefficients A P 0
  let c := C.physicalCoefficients
  let : Fact ((0 : ℝ) ≤ d.T) := ⟨A.T_pos.le⟩
  have h := completed_physical_coefficients C L
  have hi := compact_generator_integrable c _ h.2.2.1 h.2.2.2.1
  have ha : StronglyAdapted (completedNatural A.T C.physicalLaw) (fun t (u : Path A.T) => u t) := by
    have hn : StronglyAdapted (planarNaturalPathFiltration A.T) (fun t (u : Path A.T) => u t) :=
      Filtration.stronglyAdapted_natural
        (fun t => (by fun_prop : Continuous (fun u : Path A.T => u t)).stronglyMeasurable)
    exact fun t => (hn t).mono (le_relativeCompletedFiltration _ _ t)
  have hh : StronglyAdapted (completedNatural A.T C.physicalLaw)
      (fun t (u : Path A.T) => Real.exp (u t).1) :=
    fun t => Real.continuous_exp.comp_stronglyMeasurable ((ha t).fst)
  exact price_martingale_of_compact_problem d A.T_pos c C.physicalLaw hi
    (physical_limit_martingale_problem C L) (physicalField_harmonic_drift d
      P.kappa P.theta P.xi P.rho C.M C.M_measurable) hh
    (fun t => (C.physical_exp_moment t).1)
    (fun s t _ => ((C.physical_exp_moment t).2).trans (C.physical_exp_moment s).2.symm)

end
end LSV.Heston
