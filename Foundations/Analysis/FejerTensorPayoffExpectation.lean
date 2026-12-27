/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.FejerTensorPointwisePayoff
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Passing two-coordinate Fejér approximation to a pricing expectation. -/

open AddCircle Filter MeasureTheory Set
open scoped Topology

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace DufetelleMath.Analysis

variable {T S : ℝ} [Fact (0 < T)] [Fact (0 < S)]

local notation "P" => AddCircle T × AddCircle S
local notation "λp" => Measure.prod (haarAddCircle (T := T)) (haarAddCircle (T := S))

/-- The two fixing payoff's Fejér mean is measurable. -/
theorem measurable_addCircleTensorFejerMean (N : ℕ) {f : P → ℂ} (hf : Measurable f) :
    Measurable (addCircleTensorFejerMean N f) := by
  have h : Measurable (fun z : P × P => addCircleTensorFejerKernel N z.2 • f (z.1-z.2)) :=
    ((continuous_addCircleTensorFejerKernel (T := T) (S := S) N).measurable.comp measurable_snd).smul
      (hf.comp (measurable_fst.sub measurable_snd))
  exact (h.stronglyMeasurable.integral_prod_right' (ν := λp)).measurable

/-- A positive product kernel preserves the uniform payoff bound. -/
theorem norm_addCircleTensorFejerMean_le (N : ℕ) (hN : 0 < N) {f : P → ℂ}
    {B : ℝ} (hB : ∀ u, ‖f u‖ ≤ B) (x : P) : ‖addCircleTensorFejerMean N f x‖ ≤ B := by
  let K := @addCircleTensorFejerKernel T S N
  have hKi : Integrable K λp :=
    (continuous_addCircleTensorFejerKernel N).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hBound (u : P) : ‖K u • f (x-u)‖ ≤ K u*B := by
    rw [norm_smul,Real.norm_of_nonneg (addCircleTensorFejerKernel_nonneg N u)]
    exact mul_le_mul_of_nonneg_left (hB _) (addCircleTensorFejerKernel_nonneg N u)
  calc
    _ ≤ ∫ u, ‖K u • f (x-u)‖ ∂λp := norm_integral_le_integral_norm _
    _ ≤ ∫ u, K u*B ∂λp := integral_mono_of_nonneg
      (ae_of_all _ fun _ => norm_nonneg _) (hKi.mul_const B) (ae_of_all _ hBound)
    _ = _ := by rw [integral_mul_const,integral_addCircleTensorFejerKernel N hN,one_mul]

/-- Pricing expectations of the two-coordinate means converge when the
pricing law gives zero mass to the discontinuities of the payoff. -/
theorem tendsto_integral_addCircleTensorFejerMean (μ : Measure P) [IsFiniteMeasure μ]
    {f : P → ℂ} (hf : Measurable f) {B : ℝ} (hB : ∀ u, ‖f u‖ ≤ B)
    (hC : ∀ᵐ u ∂μ, ContinuousAt f u) :
    Tendsto (fun N => ∫ u, addCircleTensorFejerMean (N+1) f u ∂μ) atTop (𝓝 (∫ u, f u ∂μ)) := by
  refine tendsto_integral_of_dominated_convergence (fun _ => B)
    (fun N => (measurable_addCircleTensorFejerMean (N+1) hf).aestronglyMeasurable)
    (integrable_const B) (fun N => ae_of_all _ (norm_addCircleTensorFejerMean_le (N+1) (Nat.succ_pos N) hB)) ?_
  filter_upwards [hC] with u hu
  exact (tendsto_addCircleTensorFejerMean hf hB hu).comp (tendsto_add_atTop_nat 1)

end DufetelleMath.Analysis
