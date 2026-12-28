/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Pointwise convergence of bounded linear tests on Bochner L² fields. -/

open Filter InnerProductSpace MeasureTheory Metric Set
open scoped ENNReal Topology RealInnerProductSpace

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace DufetelleMath.Analysis

/-- A pointwise convergent sequence of bounded linear tests on a Banach
space converges strongly after application to a fixed Bochner L² field. -/
theorem tendsto_compLpL_of_pointwise_scalar {X V : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (L : ℕ → V →L[ℝ] ℝ) (L₀ : V →L[ℝ] ℝ) (u : Lp V 2 μ)
    (h : ∀ x, Tendsto (fun n => L n x) atTop (𝓝 (L₀ x))) :
    Tendsto (fun n => (L n).compLpL 2 μ u) atTop (𝓝 (L₀.compLpL 2 μ u)) := by
  obtain ⟨C,hC⟩ := banach_steinhaus (g := L) fun x => by
    obtain ⟨C,hC⟩ := (Metric.isBounded_range_of_tendsto (fun n => L n x) (h x)).exists_norm_le
    exact ⟨C,fun n => hC _ ⟨n,rfl⟩⟩
  have hC₀ : 0 ≤ C := (norm_nonneg (L 0)).trans (hC 0)
  let W (n : ℕ) := (L n).compLpL 2 μ u
  let w := L₀.compLpL 2 μ u
  let f (n : ℕ) (x : X) := (L n (u x)-L₀ (u x))^2
  let d := C+‖L₀‖
  have hd : 0 ≤ d := add_nonneg hC₀ (norm_nonneg _)
  have hI : Integrable (fun x => d^2*‖u x‖^2) μ := ((Lp.memLp u).norm.integrable_sq).const_mul _
  have hM (n : ℕ) : AEStronglyMeasurable (f n) μ := by
    have hn := (L n).continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable u)
    have h₀ := L₀.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable u)
    exact (hn.sub h₀).pow 2
  have hDom (n : ℕ) (x : X) : ‖f n x‖ ≤ d^2*‖u x‖^2 := by
    have hN : ‖L n (u x)-L₀ (u x)‖ ≤ d*‖u x‖ := by
      rw [add_mul]
      exact (norm_sub_le _ _).trans (add_le_add (((L n).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (hC n) (norm_nonneg _))) (L₀.le_opNorm _))
    change ‖(L n (u x)-L₀ (u x))^2‖ ≤ _
    rw [norm_pow, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hN 2
  have hLim (x : X) : Tendsto (fun n => f n x) atTop (𝓝 (0 : ℝ)) := by
    have hn := (h (u x)).sub (tendsto_const_nhds (x := L₀ (u x)))
    simpa only [sub_self,zero_pow (by decide : (2 : ℕ) ≠ 0),f] using hn.pow 2
  have hIntegral := tendsto_integral_filter_of_dominated_convergence (f := fun _ => 0)
    (fun x => d^2*‖u x‖^2) (Eventually.of_forall hM)
    (Eventually.of_forall fun n => ae_of_all _ (hDom n)) hI (ae_of_all _ hLim)
  rw [integral_zero] at hIntegral
  have he (n : ℕ) : ‖W n-w‖^2 = ∫ x, f n x ∂μ := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (W n) w,(L n).coeFn_compLpL u,L₀.coeFn_compLpL u]
      with x hSub hW hw
    change W n x = _ at hW
    change w x = _ at hw
    rw [hSub,Pi.sub_apply,hW,hw,real_inner_self_eq_norm_sq]
    simp only [Real.norm_eq_abs,sq_abs,f]
  have hSquare : Tendsto (fun n => ‖W n-w‖^2) atTop (𝓝 0) := hIntegral.congr fun n => (he n).symm
  have hNorm := Real.continuous_sqrt.continuousAt.tendsto.comp hSquare
  rw [Real.sqrt_zero] at hNorm
  change Tendsto W atTop (𝓝 w)
  rw [tendsto_iff_dist_tendsto_zero]
  refine hNorm.congr fun n => ?_
  rw [dist_eq_norm]
  exact Real.sqrt_sq (norm_nonneg _)

end DufetelleMath.Analysis
