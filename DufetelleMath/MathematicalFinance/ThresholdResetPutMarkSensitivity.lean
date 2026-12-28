/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.ThresholdResetPutHolomorphicMarks
import DufetelleMath.MathematicalFinance.ThresholdResetPutMarks
import Foundations.Analysis.ComplexPriceCauchy
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! Differentiated layer prices and the quadratic remainder of a threshold reset put. -/

open Filter MeasureTheory Metric Set
open scoped NNReal Topology

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

/-- The expected capped reset put integrates the double marks only up to the eligibility threshold. -/
theorem integral_thresholdResetPut_eq_integral_markPrices_Iic (B : ℝ) (μ : Measure (ℝ × ℝ))
    [IsFiniteMeasure μ] :
    (∫ p, thresholdResetPut B p.1 p.2 ∂μ) = ∫ u in Iic B, ∫ p, thresholdResetPutFirstMark B u p.1 *
      (Iic u).indicator (fun _ : ℝ => (1 : ℝ)) p.2 ∂μ := by
  rw [integral_thresholdResetPut_eq_integral_markPrices]
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro u hu
  have hφ (p : ℝ × ℝ) : p.1 ∉ Icc u B := fun hp => hu (hp.1.trans hp.2)
  simp [thresholdResetPutFirstMark,indicator_of_notMem,hφ]

/-- A common envelope for the mark prices gives the derivative of their integral
and the exact Cauchy quadratic remainder on the half-disc. -/
theorem thresholdResetPutMarkPrices_hasDerivAt_and_remainder {a : ℝ} (ha : 0 < a) (B : ℝ)
    {r : ℝ≥0} (hr : 0 < r) {K : ℝ} (hK : 0 ≤ K) (F : ℂ → ℝ → ℂ)
    (hMeas : ∀ z, AEStronglyMeasurable (F z) (volume.restrict (Iic B)))
    (hDiff : ∀ᵐ u ∂(volume.restrict (Iic B)), DiffContOnCl ℂ (F · u) (ball 0 r))
    (hBound : ∀ᵐ u ∂(volume.restrict (Iic B)), ∀ z ∈ closedBall 0 (r : ℝ),
      ‖F z u‖ ≤ K*(Real.sqrt (1 + |u|)*Real.exp (a*u))) :
    let V := fun z => ∫ u in Iic B, F z u
    let D := ∫ u in Iic B, deriv (F · u) 0
    HasDerivAt V D 0 ∧ ∀ z : ℂ, ‖z‖ ≤ (r : ℝ)/2 →
      ‖V z-V 0-D*z‖ ≤ 2*(∫ u in Iic B, K*(Real.sqrt (1 + |u|)*Real.exp (a*u)))*‖z‖^2/(r : ℝ)^2 := by
  intro V D
  let μ : Measure ℝ := volume.restrict (Iic B)
  let P (u : ℝ) := K*(Real.sqrt (1 + |u|)*Real.exp (a*u))
  have hP : Integrable P μ := (integrableOn_thresholdResetPutMarkEnvelope ha B).const_mul K
  have hP₀ : ∀ᵐ u ∂μ, 0 ≤ P u := Eventually.of_forall fun _ => by dsimp only [P]; positivity
  have hr' : 0 < (r : ℝ) := hr
  have hBoundary : ∀ᵐ u ∂μ, DiffContOnCl ℂ (F · u) (ball 0 r) ∧
      ∀ z ∈ sphere 0 (r : ℝ), ‖F z u‖ ≤ P u := by
    filter_upwards [hDiff,hBound] with u hu hb
    exact ⟨hu,fun z hz => hb z (sphere_subset_closedBall hz)⟩
  have hValue (z : ℂ) (hz : ‖z‖ ≤ (r : ℝ)/2) : Integrable (fun u => F z u) μ :=
    hP.mono' (hMeas z) (hBound.mono fun _ hb => hb z (by
      rw [mem_closedBall,dist_zero_right]
      exact hz.trans (half_le_self hr'.le)))
  have hDerivative : ∀ᵐ u ∂μ, HasDerivAt (F · u) (deriv (F · u) 0) 0 :=
    hDiff.mono fun _ h => (h.differentiableOn.differentiableAt (ball_mem_nhds _ hr')).hasDerivAt
  have hDerivMeas : AEStronglyMeasurable (fun u => deriv (F · u) 0) μ := by
    refine aestronglyMeasurable_of_tendsto_ae (𝓝[≠] (0 : ℂ)) (f := fun z u => slope (F · u) 0 z) ?_ ?_
    · intro z
      simp only [slope_def_field,sub_zero,div_eq_mul_inv]
      change AEStronglyMeasurable ((F z - F 0) * fun _ => z⁻¹) μ
      exact ((hMeas z).sub (hMeas 0)).mul aestronglyMeasurable_const
    · exact hDerivative.mono fun _ h => h.tendsto_slope
  have hDerivInt : Integrable (fun u => deriv (F · u) 0) μ := by
    refine (hP.div_const (r : ℝ)).mono' hDerivMeas ?_
    filter_upwards [hBoundary] with u hu
    exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr' hu.1 hu.2
  exact integral_cauchy_linear_remainder_and_deriv μ (fun u z => F z u) hr P hP hP₀ hBoundary hValue hDerivInt

end DufetelleMath.MathematicalFinance
