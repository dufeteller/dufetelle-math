/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.CompensationGreen

/-!
# Control of the lower order terms by pointwise convergence of the primitives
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


open Layer

theorem error_limit (L : ℕ → Layer T R) (F : ℕ → Field T R)
    {A B C : ℝ} {g : ℝ → ℝ}
    (hA : ∀ i, ∀ᵐ z ∂box T R, ‖(L i).U z‖ ≤ A)
    (hB : ∀ i, ∀ᵐ z ∂box T R, ‖F i z‖ ≤ B)
    (hm : Measurable g) (hc : ∀ x, |x| ≤ 2*R → ‖g x‖ ≤ C)
    (ht : ∀ᵐ z ∂box T R, Tendsto (fun n => (L n).convolve g z) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ z, F n z*(L n).convolve g z ∂box T R) atTop (𝓝 0) := by
  let d := A*C*(space R).real univ
  have hh : (∫ _ : Site, (0:ℝ) ∂box T R) = 0 := by simp
  rw [← hh]
  refine tendsto_integral_of_dominated_convergence (fun _ => |B| * d)
    (fun n => ((F n).measurable.mul ((L n).convolve_meas hm)).aestronglyMeasurable)
    (integrable_const _) (fun n => ?_) ?_
  · filter_upwards [hB n,(L n).average_bound (hA n) hc] with z hf hg
    rw [norm_mul]
    exact mul_le_mul (hf.trans (le_abs_self _)) hg (norm_nonneg _) (abs_nonneg _)
  filter_upwards [ht,ae_all_iff.mpr hB] with z hz hf
  have hv : Tendsto (fun n => B * ‖(L n).convolve g z‖) atTop (𝓝 0) := by
    simpa using hz.norm.const_mul B
  refine squeeze_zero_norm ?_ hv
  intro n
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hf n) (norm_nonneg _)

theorem Layer.split (L : Layer T R) :
    (∫ z, L.V z*L.U z ∂box T R) =
      -((∫ z, L.F z*L.convolve green z ∂box T R) +
        ∫ z, L.H z*L.convolve jump z ∂box T R) := by
  obtain ⟨A,hA⟩ := L.U.bound
  have hf := L.F.integrable.mul_bdd (L.convolve_meas green_meas).aestronglyMeasurable
    (L.average_bound hA green_bound)
  have hh := L.H.integrable.mul_bdd (L.convolve_meas jump_meas).aestronglyMeasurable
    (L.average_bound hA (fun x _ => jump_bound x))
  have hv := L.V.integrable.mul_bdd L.U.measurable.aestronglyMeasurable hA
  have he := L.identity
  rw [integral_add (hf.fun_add hh) hv,integral_add hf hh] at he
  exact eq_neg_of_add_eq_zero_right he

theorem compensated (L : ℕ → Layer T R) {A B C : ℝ}
    (hA : ∀ i, ∀ᵐ z ∂box T R, ‖(L i).U z‖ ≤ A)
    (hB : ∀ i, ∀ᵐ z ∂box T R, ‖(L i).F z‖ ≤ B)
    (hC : ∀ i, ∀ᵐ z ∂box T R, ‖(L i).H z‖ ≤ C)
    (hg : ∀ᵐ z ∂box T R, Tendsto (fun n => (L n).convolve green z) atTop (𝓝 0))
    (hj : ∀ᵐ z ∂box T R, Tendsto (fun n => (L n).convolve jump z) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ z, (L n).V z*(L n).U z ∂box T R) atTop (𝓝 0) := by
  have h₁ := error_limit L (fun n => (L n).F) hA hB green_meas green_bound hg
  have h₂ := error_limit L (fun n => (L n).H) hA hC jump_meas (fun x _ => jump_bound x) hj
  simp_rw [Layer.split]
  simpa only [add_zero,neg_zero] using (h₁.add h₂).neg

end Compensation

end
end LSV.Calibration.CIR
