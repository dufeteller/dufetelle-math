/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Dominated convergence in a square-integrable Bochner space. -/

open Filter MeasureTheory
open scoped ENNReal Topology

set_option autoImplicit false

namespace DufetelleMath.Analysis

/-- Square-integrable representatives with an integrable bound on their squared
error converge in Bochner norm if their errors tend to zero pointwise. -/
theorem tendsto_Lp_two_of_dominated_convergence {α ι X : Type*} [MeasurableSpace α]
    {μ : Measure α} [NormedAddCommGroup X] {l : Filter ι} [l.IsCountablyGenerated]
    (u : ι → Lp X 2 μ) (v : Lp X 2 μ) (F : ι → α → X) (bound : α → ℝ)
    (hF : ∀ i, F i =ᵐ[μ] u i) (hI : Integrable bound μ)
    (hB : ∀ᶠ i in l, ∀ᵐ x ∂μ, ‖F i x-v x‖^2 ≤ bound x)
    (h : ∀ᵐ x ∂μ, Tendsto (fun i => F i x) l (𝓝 (v x))) :
    Tendsto u l (𝓝 v) := by
  let k (i : ι) (x : α) := ‖F i x-v x‖^2
  have hM (i : ι) : AEStronglyMeasurable (k i) μ :=
    ((((Lp.aestronglyMeasurable (u i)).congr (hF i).symm).sub
      (Lp.aestronglyMeasurable v)).norm).pow 2
  have hB' : ∀ᶠ i in l, ∀ᵐ x ∂μ, ‖k i x‖ ≤ bound x := by
    filter_upwards [hB] with i hi
    filter_upwards [hi] with x hx
    simpa only [k, Real.norm_of_nonneg (sq_nonneg _)] using hx
  have hLim : ∀ᵐ x ∂μ, Tendsto (fun i => k i x) l (𝓝 (0 : ℝ)) := by
    filter_upwards [h] with x hx
    simpa only [k, sub_self, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] using
      (hx.sub (tendsto_const_nhds (x := v x))).norm.pow 2
  have hD := tendsto_integral_filter_of_dominated_convergence (f := fun _ => 0)
    bound (Eventually.of_forall hM) hB' hI hLim
  rw [integral_zero] at hD
  have he (i : ι) : dist (u i) v = Real.sqrt (∫ x, k i x ∂μ) := by
    rw [dist_eq_norm,Lp.norm_def,toReal_eLpNorm,
      lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by simp)
        (Lp.aestronglyMeasurable (u i-v)),Real.sqrt_eq_rpow]
    simp only [ENNReal.toReal_ofNat]
    rw [show (2 : ℝ)⁻¹ = 1/2 by norm_num]
    congr 1
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (u i) v,hF i] with x hx hxi
    rw [hx,Pi.sub_apply,Real.rpow_two]
    exact congrArg (fun a : X => ‖a-v x‖^2) hxi.symm
  rw [tendsto_iff_dist_tendsto_zero]
  simpa only [Real.sqrt_zero,Function.comp_def,← he] using
    Real.continuous_sqrt.continuousAt.tendsto.comp hD

end DufetelleMath.Analysis
