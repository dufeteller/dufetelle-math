/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.CompensationLimits

/-!
# Bounds and convergence of the spatial averages on a finite cylinder
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

namespace Compensation
open scoped ContDiff

variable {T R t x y : ℝ}

variable {g : ℝ → ℝ} (L : Layer T R)

namespace Layer


theorem width {x y : ℝ} (hx : x ∈ Icc (-R) R) (hy : y ∈ Icc (-R) R) :
    |x-y| ≤ 2*R := abs_le.mpr (by constructor <;> linarith [hx.1,hx.2,hy.1,hy.2])

theorem average_limit {k : ℕ → ℝ → ℝ} {C : ℝ} (hm : ∀ i, Measurable (k i))
    (hk : ∀ i x, |x| ≤ 2*R → ‖k i x‖ ≤ C) (ht : ∀ x, Tendsto (fun n => k n x) atTop (𝓝 (g x))) :
    ∀ᵐ z ∂box T R, Tendsto (fun i => L.convolve (k i) z) atTop (𝓝 (L.convolve g z)) := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae L.U.integrable.prod_right_ae,
    in_box] with z hi hz
  have he : Measurable (fun y => L.U (z.1,y)) :=
    L.U.measurable.comp (measurable_const.prodMk measurable_id)
  refine tendsto_integral_of_dominated_convergence (fun y => ‖L.U (z.1,y)‖*C)
    (fun i => (he.mul ((hm i).comp (measurable_const.sub measurable_id))).aestronglyMeasurable)
    (hi.norm.mul_const _) (fun i => ?_) (ae_of_all _ fun y => (ht _).const_mul _)
  filter_upwards [in_space] with y hy
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hk _ _ (width hz.2 hy)) (norm_nonneg _)

theorem average_bound {A C : ℝ} (ha : ∀ᵐ z ∂box T R, ‖L.U z‖ ≤ A)
    (hk : ∀ x, |x| ≤ 2*R → ‖g x‖ ≤ C) :
    ∀ᵐ z ∂box T R, ‖L.convolve g z‖ ≤ A*C*(space R).real univ := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (Measure.ae_ae_of_ae_prod ha),
    in_box] with z hz ht
  apply norm_integral_le_of_norm_le_const
  filter_upwards [hz,in_space] with y hy hr
  rw [norm_mul]
  exact mul_le_mul hy (hk _ (width ht.2 hr)) (norm_nonneg _) ((norm_nonneg _).trans hy)

theorem mollify_limit :
    ∀ᵐ z ∂box T R, Tendsto (fun n => L.convolve (entropyScalarKernel n) z) atTop (𝓝 (L.U z)) := by
  refine (Measure.ae_prod_iff_ae_ae
    (measurableSet_tendsto_fun (fun n => L.convolve_meas
      (entropyScalarKernel_smooth n).continuous.measurable) L.U.measurable)).mpr ?_
  exact L.U.integrable.prod_right_ae.mono fun t ht => bump_limit ht

theorem mollify_bound {A : ℝ} (ha : ∀ᵐ z ∂box T R, ‖L.U z‖ ≤ A) (n : ℕ) :
    ∀ᵐ z ∂box T R, ‖L.convolve (entropyScalarKernel n) z‖ ≤ |A| := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (Measure.ae_ae_of_ae_prod ha)]
    with z hz
  have hi : Integrable (fun y => entropyScalarKernel n (z.2-y)) :=
    ((entropyScalarBump n).integrable_normed (μ := volume)).comp_sub_left _
  refine (norm_integral_le_of_norm_le (hi.integrableOn.const_mul |A|) ?_).trans ?_
  · filter_upwards [hz] with y hy
    rw [norm_mul,Real.norm_of_nonneg (entropyScalarKernel_nonnegative _ _)]
    exact mul_le_mul_of_nonneg_right (hy.trans (le_abs_self A))
      (entropyScalarKernel_nonnegative _ _)
  refine (integral_mono_measure Measure.restrict_le_self (ae_of_all _ fun _ =>
    mul_nonneg (abs_nonneg _) (entropyScalarKernel_nonnegative _ _)) (hi.const_mul |A|)).trans ?_
  rw [integral_const_mul,integral_sub_left_eq_self,entropyScalarKernel,
    (entropyScalarBump n).integral_normed,mul_one]

end Layer

end Compensation

end
end LSV.Calibration.CIR
