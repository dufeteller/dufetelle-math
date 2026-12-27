/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.RootBudget
import Foundations.Analysis.WeakHilbertCompactness

/-!
# A common weak L² limit against all square integrable tests
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section


open scoped InnerProductSpace
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem square_norm {g : Ω → ℝ} (hg : MemLp g 2 μ) :
    ‖hg.toLp g‖^2 = ∫ z, g z^2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hg.coeFn_toLp] with z hz
  rw [hz,Real.inner_apply,pow_two]

theorem square_limit {g : ℕ → Ω → ℝ} {K : ℝ} (hk : 0 < K)
    (hg : ∀ n, MemLp (g n) 2 μ ∧ (∫ z, g n z^2 ∂μ) ≤ K) :
    ∃ G : Ω → ℝ, Measurable G ∧ MemLp G 2 μ ∧ (∫ z, G z^2 ∂μ) ≤ K ∧
      ∀ f : Ω → ℝ, MemLp f 2 μ →
        Tendsto (fun n => ∫ z, g n z * f z ∂μ) (Ultrafilter.of atTop : Ultrafilter ℕ)
          (𝓝 (∫ z, G z*f z ∂μ)) := by
  let u (n) := (hg n).1.toLp (g n)
  have hn (n) : ‖u n‖ ≤ √K := by
    refine (sq_le_sq₀ (norm_nonneg _) (sqrt_nonneg _)).mp ?_
    rw [sq_sqrt hk.le,square_norm]
    exact (hg n).2
  obtain ⟨U,hU⟩ := hilbert_weak_limit_ultrafilter u (Ultrafilter.of atTop) (√K)
    (Eventually.of_forall hn)
  have hu : ⟪U,U⟫_ℝ ≤ √K*‖U‖ := by
    apply le_of_tendsto (hU U)
    exact Eventually.of_forall fun n => (real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (hn n) (norm_nonneg _))
  rw [real_inner_self_eq_norm_sq] at hu
  have hh : ‖U‖ ≤ √K := by nlinarith [sqrt_nonneg K]
  refine ⟨U,(Lp.stronglyMeasurable U).measurable,Lp.memLp U,?_,fun f hf => ?_⟩
  · rw [← square_norm (Lp.memLp U),Lp.toLp_coeFn,← sq_sqrt hk.le]
    exact pow_le_pow_left₀ (norm_nonneg _) hh 2
  have he (V : Lp ℝ 2 μ) : ⟪V,hf.toLp f⟫_ℝ = ∫ z, V z * f z ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp] with z hz
    rw [hz,Real.inner_apply,mul_comm]
  rw [← he U]
  apply (hU (hf.toLp f)).congr'
  refine Eventually.of_forall fun n => ?_
  dsimp only
  rw [he]
  apply integral_congr_ae
  filter_upwards [(hg n).1.coeFn_toLp] with z hz
  exact congrArg (· * f z) hz

end
end LSV.Calibration.CIR
