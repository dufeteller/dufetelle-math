/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.TimePrimitiveLp

/-! Orthogonal time-cell centering and a Bochner Poincaré estimate. -/

open MeasureTheory Set
open scoped InnerProductSpace

namespace DufetelleMath.Analysis

variable {α E : Type*} [MeasurableSpace α]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {μ : Measure α} [IsFiniteMeasure μ]

/-- Subtracting the cell average minimizes the L² distance to a constant
time path. The Pythagorean identity records the exact defect. -/
theorem bochner_cell_average_pythagoras (f : Lp E 2 μ) (hμ : 0 < μ.real univ) (c : E) :
    let m := (μ.real univ)⁻¹ • ∫ t, f t ∂μ
    ‖f - Lp.const 2 μ c‖ ^ 2 =
      ‖f - Lp.const 2 μ m‖ ^ 2 + ‖Lp.const 2 μ (m - c)‖ ^ 2 := by
  intro m
  let g := f - Lp.const 2 μ m
  have hg : (∫ t, g t ∂μ) = 0 := by
    have hsub : g =ᵐ[μ] fun t => f t - m :=
      (Lp.coeFn_sub f (Lp.const 2 μ m)).trans ((Lp.coeFn_const 2 μ m).mono
        (fun _ ht => by simp only [Pi.sub_apply, ht, Function.const_apply]))
    have hf : Integrable f μ := (Lp.memLp f).integrable (by norm_num)
    rw [integral_congr_ae hsub, integral_sub hf (integrable_const _), integral_const]
    change (∫ t, f t ∂μ) - (μ.real univ) • ((μ.real univ)⁻¹ • ∫ t, f t ∂μ) = 0
    rw [smul_smul, mul_inv_cancel₀ hμ.ne', one_smul, sub_self]
  have horth : ⟪g, Lp.const 2 μ (m - c)⟫_ℝ = 0 := by
    rw [real_inner_comm]
    have h := L2.inner_indicatorConstLp_eq_inner_setIntegral ℝ MeasurableSet.univ
      (measure_ne_top μ univ) (m - c) g
    simpa only [indicatorConstLp_univ, Measure.restrict_univ, hg, inner_zero_right] using h
  have he : f - Lp.const 2 μ c = g + Lp.const 2 μ (m - c) := by
    change f - Lp.const 2 μ c = (f - Lp.const 2 μ m) + Lp.const 2 μ (m - c)
    rw [map_sub]
    abel
  rw [he]
  simpa only [pow_two] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero g _ horth

/-- Subtracting the cell average is contractive in Bochner L². -/
theorem norm_sub_bochner_cell_average_le (f : Lp E 2 μ) (hμ : 0 < μ.real univ) :
    let m := (μ.real univ)⁻¹ • ∫ t, f t ∂μ
    ‖f - Lp.const 2 μ m‖ ≤ ‖f‖ := by
  intro m
  have hp : ‖f‖ ^ 2 = ‖f - Lp.const 2 μ m‖ ^ 2 + ‖Lp.const 2 μ m‖ ^ 2 := by
    simpa only [map_zero, sub_zero] using bochner_cell_average_pythagoras f hμ (0 : E)
  nlinarith [norm_nonneg (f - Lp.const 2 μ m), norm_nonneg f, sq_nonneg ‖Lp.const 2 μ m‖]

set_option maxHeartbeats 1000000 in
/-- Centering the derivative on one cell costs at most the cell length
times the L² norm of its time derivative when it is given as a primitive. -/
theorem norm_centered_timePrimitiveLp_le
    {ν : Measure ℝ} [IsFiniteMeasure ν] [NullSingletonClass ν]
    (hν : 0 < ν.real univ) (a : ℝ) (f : Lp E 2 ν) :
    let v := timePrimitiveLp a f
    let m := (ν.real univ)⁻¹ • ∫ t, v t ∂ν
    ‖v - Lp.const 2 ν m‖ ≤ ν.real univ * ‖f‖ := by
  intro v m
  let P : Lp E 2 ν →L[ℝ] Lp E 2 ν := timePrimitiveLp a
  have hP : ‖P‖ ≤ ν.real univ := norm_timePrimitiveLp_le (E := E) (μ := ν) a
  exact (norm_sub_bochner_cell_average_le (μ := ν) v hν).trans (P.le_of_opNorm_le hP f)

set_option maxHeartbeats 1000000 in
/-- On a cell, the difference between the primitive and the interpolated
primitive is bounded by the cell length times the L² norm of its derivative. -/
theorem norm_timePrimitiveLp_sub_primitive_cell_average_le
    {ν : Measure ℝ} [IsFiniteMeasure ν] [NullSingletonClass ν]
    (hν : 0 < ν.real univ) (a : ℝ) (f : Lp E 2 ν) :
    let m := (ν.real univ)⁻¹ • ∫ t, f t ∂ν
    ‖timePrimitiveLp a f - timePrimitiveLp a (Lp.const 2 ν m)‖ ≤ ν.real univ * ‖f‖ := by
  intro m
  let P : Lp E 2 ν →L[ℝ] Lp E 2 ν := timePrimitiveLp a
  have hP : ‖P‖ ≤ ν.real univ := norm_timePrimitiveLp_le (E := E) (μ := ν) a
  have hc : ‖f - Lp.const 2 ν m‖ ≤ ‖f‖ := norm_sub_bochner_cell_average_le (μ := ν) f hν
  change ‖P f - P (Lp.const 2 ν m)‖ ≤ _
  rw [← P.map_sub]
  exact (P.le_of_opNorm_le hP _).trans (mul_le_mul_of_nonneg_left hc measureReal_nonneg)

/-- On the actual interval cell, the primitive of a constant rate is
represented by the affine function with that rate and zero initial value. -/
theorem timePrimitiveLp_const_on_interval {a b : ℝ} (c : E) :
    let ν := volume.restrict (Ioc a b)
    timePrimitiveLp a (Lp.const 2 ν c) =ᵐ[ν] fun t => (t - a) • c := by
  intro ν
  have hp : timePrimitiveLp a (Lp.const 2 ν c) =ᵐ[ν]
      fun t => ∫ s in a..t, (Lp.const 2 ν c) s ∂ν :=
    timePrimitiveLp_coe a (Lp.const 2 ν c)
  filter_upwards [hp, ae_restrict_mem (μ := volume) (s := Ioc a b) measurableSet_Ioc] with t ht hmem
  rw [ht]
  have hc : (∫ s in a..t, (Lp.const 2 ν c) s ∂ν) = ∫ _ in a..t, c ∂ν :=
    intervalIntegral.integral_congr_ae_restrict (ae_restrict_of_ae (Lp.coeFn_const 2 ν c))
  rw [hc, intervalIntegral.integral_of_le hmem.1.le, setIntegral_const]
  change ((volume.restrict (Ioc a b)) (Ioc a t)).toReal • c = (t-a) • c
  rw [Measure.restrict_apply measurableSet_Ioc, inter_eq_left.mpr (Ioc_subset_Ioc_right hmem.2),
    Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hmem.1.le)]

omit [CompleteSpace E] in
/-- The affine path with the average rate has the same endpoint increment
as the original primitive. -/
theorem bochner_cell_average_affine_endpoint {a b : ℝ} (hab : a < b)
    (f : Lp E 2 (volume.restrict (Ioc a b))) :
    let ν := volume.restrict (Ioc a b)
    let m := (ν.real univ)⁻¹ • ∫ t, f t ∂ν
    (b-a) • m = ∫ t in a..b, f t ∂ν := by
  intro ν m
  have hν : ν.real univ = b-a := by
    simp [ν, Measure.real, Real.volume_Ioc, hab.le]
  dsimp only [m]
  rw [hν, smul_smul, mul_inv_cancel₀ (sub_ne_zero.mpr hab.ne'), one_smul,
    intervalIntegral.integral_of_le hab.le]
  change _ = ∫ t, f t ∂((volume.restrict (Ioc a b)).restrict (Ioc a b))
  rw [Measure.restrict_restrict_of_subset (subset_rfl : Ioc a b ⊆ Ioc a b)]

end DufetelleMath.Analysis
