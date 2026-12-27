/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.BochnerSquareDominatedConvergence
import Foundations.Analysis.TranslationGeneratorBound

/-! Strong translation derivatives of square-integrable Bochner data. -/

open Filter MeasureTheory Set
open scoped ENNReal Topology

set_option autoImplicit false

namespace DufetelleMath.Analysis

/-- A pointwise strong translation derivative that belongs to the Bochner
space differentiates the lifted orbit. The group norm supplies domination. -/
theorem hasDerivAt_bochnerTranslation_of_ae {α X : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (Q : ℝ → X →L[ℝ] X) (h₀ : Q 0 = ContinuousLinearMap.id ℝ X)
    (hAdd : ∀ a b, Q (a+b) = (Q a).comp (Q b)) {c : ℝ} (hc : 0 ≤ c)
    (hBound : ∀ d, ‖Q d‖ ≤ Real.exp (c*|d|)) (u v : Lp X 2 μ)
    (h : ∀ᵐ x ∂μ, HasDerivAt (fun d => Q d (u x)) (v x) 0) :
    HasDerivAt (fun d => (Q d).compLpL 2 μ u) v 0 := by
  let V (d : ℝ) := (Q d).compLpL 2 μ u
  have hZero : V 0 = u := by
    apply Lp.ext
    filter_upwards [(Q 0).coeFn_compLpL u] with x hx
    change V 0 x = _ at hx
    rw [hx,h₀,ContinuousLinearMap.id_apply]
  rw [hasDerivAt_iff_tendsto_slope_zero]
  simp only [zero_add]
  change Tendsto (fun d : ℝ => d⁻¹ • (V d-V 0)) (𝓝[≠] 0) (𝓝 v)
  rw [hZero]
  let F (d : ℝ) (x : α) := d⁻¹ • (Q d (u x)-u x)
  let C := Real.exp c+1
  have hF (d : ℝ) : F d =ᵐ[μ] ⇑(d⁻¹ • (V d-u) : Lp X 2 μ) := by
    filter_upwards [Lp.coeFn_smul d⁻¹ (V d-u),Lp.coeFn_sub (V d) u,
      (Q d).coeFn_compLpL u] with x hScale hSub hV
    change V d x = _ at hV
    rw [hScale,Pi.smul_apply,hSub,Pi.sub_apply,hV]
  have hV := ((Lp.memLp v).norm.integrable_sq).const_mul (C^2)
  refine tendsto_Lp_two_of_dominated_convergence _ v F _ hF hV ?_ ?_
  · have hSmall : ∀ᶠ d : ℝ in 𝓝[≠] 0, |d| < 1 := nhdsWithin_le_nhds
      ((continuous_abs.continuousAt (x := (0 : ℝ))).tendsto.eventually
        (gt_mem_nhds (by norm_num : |(0 : ℝ)| < 1)))
    have hNe : ∀ᶠ d : ℝ in 𝓝[≠] 0, d ≠ 0 := self_mem_nhdsWithin
    filter_upwards [hSmall,hNe] with d hd hNe
    filter_upwards [h] with x hx
    have hInc := norm_translationOrbit_sub_le Q h₀ hAdd hc hBound (u x) (v x) hx d
    have hE : Real.exp (c*|d|) ≤ Real.exp c := Real.exp_le_exp.mpr (by nlinarith [abs_nonneg d])
    have hNorm : ‖F d x‖ ≤ Real.exp c * ‖v x‖ := by
      change ‖d⁻¹ • (Q d (u x)-u x)‖ ≤ _
      rw [norm_smul,Real.norm_eq_abs,abs_inv]
      calc
        _ ≤ |d|⁻¹ * ((Real.exp (c*|d|)*‖v x‖)*|d|) :=
          mul_le_mul_of_nonneg_left hInc (inv_nonneg.mpr (abs_nonneg _))
        _ = Real.exp (c*|d|)*‖v x‖ := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right hE (norm_nonneg _)
    rw [← mul_pow]
    apply pow_le_pow_left₀ (norm_nonneg _) _ 2
    exact (norm_sub_le _ _).trans (by dsimp only [C]; rw [add_mul,one_mul]; gcongr)
  · filter_upwards [h] with x hx
    simpa only [F,zero_add,h₀,ContinuousLinearMap.id_apply] using hx.tendsto_slope_zero

end DufetelleMath.Analysis
