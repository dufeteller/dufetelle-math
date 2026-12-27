/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Classical.OriginalGlobalPriceMartingale
import LSV.LocalMartingaleInitialShift
import LSV.NonnegativeLocalSupermartingale

/-! The true price martingale from the compact-test martingale problem and constant expectation. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV.HestonPreparation

noncomputable section

theorem exponential_generator_zero (c : PlanarCoefficientField)
    (hb : ∀ w, c.drift 0 w = -c.covariance 0 w/2)
    (w : ℝ × (ℝ × ℝ)) :
    c.generator (fun z => Real.exp z.1) w = 0 := by
  rw [PlanarCoefficientField.generator_formula]
  simp only [exponential_price_partialX, exponential_price_partialY]
  simp only [partialY, fderiv_fun_const, Pi.zero_apply, ContinuousLinearMap.zero_apply]
  rw [hb w]
  ring

-- E4: proof adapted from OriginalGlobalPriceMartingale.lean, lines 42–86.
-- The carrier d is used only for d.T and the generic localization call.
theorem price_martingale_of_compact_problem
    (d : OriginalLSVCoefficientValues) (hT : 0 < d.T)
    [Fact ((0 : ℝ) ≤ d.T)] (c : PlanarCoefficientField)
    (P : ProbabilityMeasure C(Icc (0 : ℝ) d.T, ℝ × ℝ))
    (hi : ∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      Integrable (c.generator φ) ((compactTimeMeasure d.T) ⊗ₘ narrowContinuousKernel
        (planarPathMarginal d.T hT.le P) (planarPathMarginal_continuous d.T hT.le P)))
    (hM : ∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      Martingale (c.pathGeneratorCompensated φ d.T hT.le)
        (planarNaturalPathFiltration d.T) (P : Measure C(Icc (0 : ℝ) d.T, ℝ × ℝ)))
    (hb : ∀ w, c.drift 0 w = -c.covariance 0 w/2)
    (ha : StronglyAdapted
      (relativeCompletedFiltration (P : Measure C(Icc (0 : ℝ) d.T, ℝ × ℝ))
        (planarNaturalPathFiltration d.T)) (fun t u => Real.exp (u t).1))
    (hXi : ∀ t : Icc (0 : ℝ) d.T,
      Integrable (fun u => Real.exp (u t).1) (P : Measure C(Icc (0 : ℝ) d.T, ℝ × ℝ)))
    (he : ∀ s t : Icc (0 : ℝ) d.T, s ≤ t →
      (∫ u, Real.exp (u t).1 ∂(P : Measure C(Icc (0 : ℝ) d.T, ℝ × ℝ))) =
      (∫ u, Real.exp (u s).1 ∂(P : Measure C(Icc (0 : ℝ) d.T, ℝ × ℝ)))) :
    Martingale (fun t u => Real.exp (u t).1)
      (relativeCompletedFiltration (P : Measure C(Icc (0 : ℝ) d.T, ℝ × ℝ))
        (planarNaturalPathFiltration d.T)) (P : Measure C(Icc (0 : ℝ) d.T, ℝ × ℝ)) := by
  let μ : Measure C(Icc (0 : ℝ) d.T, ℝ × ℝ) := P
  let ℱ := relativeCompletedFiltration μ (planarNaturalPathFiltration d.T)
  have hl := d.planar_smooth_generator_local_martingale_of_compact_tests hT c P hi hM
    (fun z => Real.exp z.1) (by fun_prop)
  have hcomp : c.pathGeneratorCompensated (fun z => Real.exp z.1) d.T hT.le =
      (fun t u => Real.exp (u t).1 - Real.exp (u ⟨0, le_rfl, hT.le⟩).1) := by
    funext t u
    simp only [PlanarCoefficientField.pathGeneratorCompensated, planarPathCoefficientIntegral,
      exponential_generator_zero c hb, integral_zero, sub_zero]
  rw [hcomp] at hl
  have hinit : Integrable (fun u : C(Icc (0 : ℝ) d.T, ℝ × ℝ) =>
      Real.exp (u ⊥).1) μ := hXi ⊥
  have hshift := local_martingale_add_initial μ ℱ _ hl _ (ha ⊥) hinit
  have hlocal : Locally (fun X => Martingale X ℱ μ) ℱ
      (fun t u => Real.exp (u t).1) μ := by
    convert hshift using 1
    funext t u
    exact (sub_add_cancel _ _).symm
  exact nonnegative_local_martingale_of_constant_expectation μ ℱ _ ha hXi
    (fun _ _ => (Real.exp_pos _).le) hlocal he

end
end LSV.HestonPreparation
