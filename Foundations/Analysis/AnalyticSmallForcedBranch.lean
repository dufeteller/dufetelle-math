import Foundations.Analysis.PreconditionedSourceBranch

/-! Small additive forcing on an analytic source without prescribed derivative budgets. -/

open Filter Metric Set
open scoped ContDiff Topology

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace DufetelleMath.Analysis

variable {X D Y : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [CompleteSpace D]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

/-- An analytic source and one invertible state derivative give a common
forcing radius and an analytic, locally unique branch for each small forcing. -/
theorem exists_analytic_small_forced_centeredSourceResidual
    (rate : X →L[ℝ] Y) (N : WithLp 1 (X × D) → Y)
    (hN : AnalyticAt ℝ N 0) (hJ : (centeredSourceResidualStateDerivative rate N 0 0).IsInvertible) :
    ∃ (r d δ : ℝ), 0 < r ∧ 0 < d ∧ 0 < δ ∧
      ∀ f : Y, ‖f‖ ≤ δ → ∃ u : D → X,
        AnalyticOnNhd ℝ u (ball 0 d) ∧
        ∀ e ∈ closedBall 0 d, u e ∈ closedBall 0 r ∧ centeredSourceResidual rate N (u e) e = f ∧
          ∀ x ∈ closedBall 0 r, centeredSourceResidual rate N x e = f → x = u e := by
  let E := WithLp 1 (X × D)
  let H₁ := ‖fderiv ℝ N 0‖+1
  let H₂ := ‖iteratedFDeriv ℝ 2 N 0‖+1
  let B := ‖(centeredSourceResidualStateDerivative rate N 0 0).inverse‖+1
  have hC : ContDiffAt ℝ (⊤ : ℕ∞ω) N 0 := hN.contDiffAt
  have hD₁ : ContinuousAt (fun z : E => ‖fderiv ℝ N z‖) 0 :=
    (hC.continuousAt_fderiv (by simp)).norm
  have hD₂ : ContinuousAt (fun z : E => ‖iteratedFDeriv ℝ 2 N z‖) 0 :=
    (hC.continuousAt_iteratedFDeriv (k := 2) (by simp)).norm
  have h₁ : ∀ᶠ z : E in 𝓝 0, ‖fderiv ℝ N z‖ < H₁ :=
    hD₁.eventually_mem (Iio_mem_nhds (lt_add_one _))
  have h₂ : ∀ᶠ z : E in 𝓝 0, ‖iteratedFDeriv ℝ 2 N z‖ < H₂ :=
    hD₂.eventually_mem (Iio_mem_nhds (lt_add_one _))
  have hAll : ∀ᶠ z : E in 𝓝 0, AnalyticAt ℝ N z ∧ ‖fderiv ℝ N z‖ < H₁ ∧ ‖iteratedFDeriv ℝ 2 N z‖ < H₂ :=
    hN.eventually_analyticAt.and (h₁.and h₂)
  obtain ⟨R,hR,hball⟩ := Metric.mem_nhds_iff.mp hAll
  have hAN : AnalyticOnNhd ℝ N (ball 0 R) := fun z hz => (hball hz).1
  have hHalf (z : E) (hz : ‖z‖ ≤ R/2) : z ∈ ball 0 R :=
    mem_ball_zero_iff.mpr (hz.trans_lt (half_lt_self hR))
  have hBound₁ (z : E) (hz : ‖z‖ ≤ R/2) : ‖fderiv ℝ N z‖ ≤ H₁ := (hball (hHalf z hz)).2.1.le
  have hBound₂ (z : E) (hz : ‖z‖ ≤ R/2) : ‖iteratedFDeriv ℝ 2 N z‖ ≤ H₂ := (hball (hHalf z hz)).2.2.le
  have hB : 0 < B := by dsimp only [B]; positivity
  have hH₁ : 0 < H₁ := by dsimp only [H₁]; positivity
  have hH₂ : 0 < H₂ := by dsimp only [H₂]; positivity
  have hJn : ‖(centeredSourceResidualStateDerivative rate N 0 0).inverse‖ ≤ B := le_add_of_nonneg_right zero_le_one
  let r := min (R/4) ((4*B*H₂)⁻¹)
  let d := min r (r/(4*B*H₁))
  let δ := (r/4)/B
  have hr : 0 < r := lt_min (by positivity) (by positivity)
  have hd : 0 < d := lt_min hr (by positivity)
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  refine ⟨r,d,δ,hr,hd,hδ,fun f hf => ?_⟩
  have hForce : B*‖f‖ ≤ r/4 := (mul_le_mul_of_nonneg_left hf hB.le).trans_eq (by dsimp only [δ]; field_simp [hB.ne'])
  obtain ⟨u,hSol,hAnalytic,_⟩ := exists_analytic_centeredSourceResidual_forced_branch rate N f
    hR hB hH₁ hH₂ hAN hBound₁ hBound₂ hJ hJn hForce
  exact ⟨u,hAnalytic,fun e he => ⟨(hSol e he).1,(hSol e he).2.1,(hSol e he).2.2.1⟩⟩

end DufetelleMath.Analysis
