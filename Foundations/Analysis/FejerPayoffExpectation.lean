import Foundations.Analysis.FejerPointwisePayoff
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-! Passing Fejér approximation to payoff expectations at almost-everywhere continuity. -/

open AddCircle Filter MeasureTheory Set
open scoped Topology

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace DufetelleMath.Analysis

variable {T : ℝ} [Fact (0 < T)]

/-- Convolution with the continuous kernel is measurable for a Borel payoff. -/
theorem measurable_addCircleFejerMean (N : ℕ) {f : AddCircle T → ℂ} (hf : Measurable f) :
    Measurable (addCircleFejerMean N f) := by
  have h : Measurable (fun z : AddCircle T × AddCircle T => addCircleFejerKernel N z.2 • f (z.1-z.2)) :=
    ((continuous_addCircleFejerKernel N).measurable.comp measurable_snd).smul
      (hf.comp (measurable_fst.sub measurable_snd))
  exact (h.stronglyMeasurable.integral_prod_right' (ν := haarAddCircle)).measurable

/-- Fejér means preserve the uniform bound of a bounded payoff. -/
theorem norm_addCircleFejerMean_le (N : ℕ) (hN : 0 < N) {f : AddCircle T → ℂ}
    {B : ℝ} (hB : ∀ u, ‖f u‖ ≤ B) (x : AddCircle T) : ‖addCircleFejerMean N f x‖ ≤ B := by
  let K := @addCircleFejerKernel T N
  have hKi : Integrable K haarAddCircle :=
    (continuous_addCircleFejerKernel N).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hBound (u : AddCircle T) : ‖K u • f (x-u)‖ ≤ K u*B := by
    rw [norm_smul,Real.norm_of_nonneg (addCircleFejerKernel_nonneg N u)]
    exact mul_le_mul_of_nonneg_left (hB _) (addCircleFejerKernel_nonneg N u)
  calc
    _ ≤ ∫ u, ‖K u • f (x-u)‖ ∂haarAddCircle := norm_integral_le_integral_norm _
    _ ≤ ∫ u, K u*B ∂haarAddCircle := integral_mono_of_nonneg
      (ae_of_all _ fun _ => norm_nonneg _) (hKi.mul_const B) (ae_of_all _ hBound)
    _ = _ := by rw [integral_mul_const,integral_addCircleFejerKernel N hN,one_mul]

/-- A pricing measure that gives full mass to continuity points admits
convergence of the Fejér payoff expectations. The pricing measure may be singular
with respect to Haar measure. -/
theorem tendsto_integral_addCircleFejerMean (μ : Measure (AddCircle T)) [IsFiniteMeasure μ]
    {f : AddCircle T → ℂ} (hf : Measurable f) {B : ℝ} (hB : ∀ u, ‖f u‖ ≤ B)
    (hC : ∀ᵐ u ∂μ, ContinuousAt f u) :
    Tendsto (fun N => ∫ u, addCircleFejerMean (N+1) f u ∂μ) atTop (𝓝 (∫ u, f u ∂μ)) := by
  refine tendsto_integral_of_dominated_convergence (fun _ => B)
    (fun N => (measurable_addCircleFejerMean (N+1) hf).aestronglyMeasurable)
    (integrable_const B) (fun N => ae_of_all _ (norm_addCircleFejerMean_le (N+1) (Nat.succ_pos N) hB)) ?_
  filter_upwards [hC] with u hu
  exact (tendsto_addCircleFejerMean hf hB hu).comp (tendsto_add_atTop_nat 1)

end DufetelleMath.Analysis
