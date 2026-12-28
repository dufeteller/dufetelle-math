/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Probability.BoundedStoppedMartingale
import LSV.Heston.CIR.LaplaceEvolution

/-! From compact stopped CIR marginal tests to their affine Laplace identity. -/

open Filter MeasureTheory ProbabilityTheory Set

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace DufetelleMath.MathematicalFinance

open LSV.HestonPreparation

/-- The nonnegative factor keeps the affine terminal Laplace test bounded by one. -/
theorem cirPhi_le_one {κ ξ ν z t y : ℝ} (hκ : 0 < κ) (hν : 0 ≤ ν) (hz : 0 ≤ z)
    (ht : 0 ≤ t) (hy : 0 ≤ y) : cirPhi κ ξ ν z t y ≤ 1 := by
  have hQ : 1 ≤ cirQ κ ξ z t :=
    le_add_of_nonneg_right (mul_nonneg (cirC_nonnegative κ ξ t hκ ht) hz)
  have hD : 0 ≤ cirD κ ξ z t := div_nonneg (mul_nonneg hz (Real.exp_nonneg _))
    ((zero_le_one : (0 : ℝ) ≤ 1).trans hQ)
  rw [cirPhi,Real.exp_le_one_iff]
  exact sub_nonpos.mpr ((mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hν)
    (Real.log_nonneg hQ)).trans (mul_nonneg hD hy))

/-- The stopped terminal marginal test is a true martingale once its
stops exhaust the horizon. This identifies the conditional CIR transform. -/
theorem condExp_cirMarginalLaplace_of_stopped_tests
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {T κ ξ ν z : ℝ} (hT : 0 ≤ T) (hκ : 0 < κ) (hν : 0 ≤ ν) (hz : 0 ≤ z)
    {ℱ : Filtration (Icc (0 : ℝ) T) (inferInstance : MeasurableSpace Ω)}
    (Y : Icc (0 : ℝ) T → Ω → ℝ) (hY : StronglyAdapted ℱ Y)
    (hPos : ∀ᵐ w ∂μ, ∀ t, 0 ≤ Y t w)
    (σ : ℕ → Ω → Icc (0 : ℝ) T)
    (hExh : ∀ᵐ w ∂μ, ∃ N : ℕ, ∀ n ≥ N, (σ n w).val = T) :
    let tT : Icc (0 : ℝ) T := ⟨T,hT,le_rfl⟩
    let F (t : Icc (0 : ℝ) T) (w : Ω) := cirPhi κ ξ ν z (T-t.val) (Y t w)
    (∀ n, Martingale (fun t w => F (min t (σ n w)) w) ℱ μ) →
    ∀ s, μ[(fun w => Real.exp (-z*Y tT w)) | ℱ s] =ᵐ[μ] F s := by
  intro tT F hStop s
  let : Fact (0 ≤ T) := ⟨hT⟩
  have hFa : StronglyAdapted ℱ F := by
    intro t
    have hC : Continuous (cirPhi κ ξ ν z (T-t.val)) :=
      continuous_iff_continuousAt.mpr fun y => (cirPhi_derivative_y κ ξ ν z (T-t.val) y).continuousAt
    exact hC.comp_stronglyMeasurable (hY t)
  have hNorm : ∀ᵐ w ∂μ, ∀ t, ‖F t w‖ ≤ 1 := by
    filter_upwards [hPos] with w hw t
    rw [Real.norm_of_nonneg (cirPhi_nonnegative κ ξ ν z (T-t.val) (Y t w))]
    exact cirPhi_le_one hκ hν hz (sub_nonneg.mpr t.prop.2) (hw t)
  have hEnd : ∀ᵐ w ∂μ, ∃ N : ℕ, ∀ n ≥ N, σ n w = ⊤ :=
    hExh.mono fun _ ⟨N,hN⟩ => ⟨N,fun n hn => Subtype.ext (hN n hn)⟩
  have hM := DufetelleMath.Probability.martingale_of_ae_bounded_exhausting_stops hFa 1 hNorm σ hEnd hStop
  have h := hM.condExp_ae_eq (show s ≤ tT from s.prop.2)
  simpa only [F,tT,sub_self,cirPhi_initial] using h

end DufetelleMath.MathematicalFinance
