/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.PositiveFactor.Scaffold.PhysicalSDEAssembly
import LSV.Heston.Model.PriceMartingale

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology ContDiff BoundedContinuousFunction
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace LSV.PositiveFactor.Scaffold
noncomputable section
open LSV.Heston LSV.HestonPreparation

/-- All-time calibration gives constant finite exponential expectation;
nonnegative local martingale plus this equality gives a true martingale.
This proof uses the same law, not another realization or a Novikov bound. -/
theorem positive_price_martingale_of_marginals
    (d : OriginalLSVCoefficientValues) (hT : 0 < d.T) [Fact ((0 : ℝ) ≤ d.T)]
    (c : PlanarCoefficientField) (P : ProbabilityMeasure (Path d.T))
    (q : Icc (0 : ℝ) d.T → ProbabilityMeasure ℝ) (m : ℝ)
    (hcal : ∀ t : Icc (0 : ℝ) d.T, (planarPathMarginal d.T hT.le P t).map Prod.fst = q t)
    (hqi : ∀ t, Integrable Real.exp (q t : Measure ℝ))
    (hqe : ∀ t, (∫ x, Real.exp x ∂(q t : Measure ℝ)) = m)
    (hD : ∀ i, Integrable (c.drift i) (occupation d.T hT.le P))
    (hC : ∀ i, Integrable (c.covariance i) (occupation d.T hT.le P))
    (hcompact : ∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      Martingale (c.pathGeneratorCompensated φ d.T hT.le) (planarNaturalPathFiltration d.T)
        (P : Measure (Path d.T)))
    (hb : ∀ w, c.drift 0 w = -c.covariance 0 w/2) :
    Martingale (fun t (u : Path d.T) => Real.exp (u t).1)
      (completedNatural d.T P) (P : Measure (Path d.T)) := by
  have hm (t : Icc (0 : ℝ) d.T) : Integrable (fun u : Path d.T => Real.exp (u t).1) (P : Measure (Path d.T)) ∧
      (∫ u : Path d.T, Real.exp (u t).1 ∂(P : Measure (Path d.T))) = m := by
    let X := fun u : Path d.T => (u t).1
    have hX : Measurable X := measurable_fst.comp (ContinuousMap.measurable_eval _)
    have he := congrArg (fun q' : ProbabilityMeasure ℝ => (q' : Measure ℝ)) (hcal t)
    rw [planarPathMarginal_of_mem d.T hT.le P t] at he
    change Measure.map Prod.fst ((P : Measure (Path d.T)).map (fun u => u t)) = _ at he
    rw [Measure.map_map measurable_fst (ContinuousMap.measurable_eval t)] at he
    change (P : Measure (Path d.T)).map X = (q t : Measure ℝ) at he
    refine ⟨(integrable_map_measure Real.continuous_exp.aestronglyMeasurable hX.aemeasurable).1
      (he ▸ hqi t),?_⟩
    change (∫ u, Real.exp (X u) ∂(P : Measure (Path d.T))) = _
    rw [← integral_map_of_stronglyMeasurable hX Real.continuous_exp.stronglyMeasurable,he]
    exact hqe t
  have ha : StronglyAdapted (completedNatural d.T P) (fun t (u : Path d.T) => u t) := by
    have hn : StronglyAdapted (planarNaturalPathFiltration d.T) (fun t (u : Path d.T) => u t) :=
      Filtration.stronglyAdapted_natural
        (fun t => (by fun_prop : Continuous (fun u : Path d.T => u t)).stronglyMeasurable)
    exact fun t => (hn t).mono (le_relativeCompletedFiltration _ _ t)
  have hE : StronglyAdapted (completedNatural d.T P) (fun t (u : Path d.T) => Real.exp (u t).1) :=
    fun t => Real.continuous_exp.comp_stronglyMeasurable ((ha t).fst)
  exact price_martingale_of_compact_problem d hT c P (compact_generator_integrable c _ hD hC)
    hcompact hb hE (fun t => (hm t).1) (fun s t _ => ((hm t).2).trans (hm s).2.symm)

end
end LSV.PositiveFactor.Scaffold
