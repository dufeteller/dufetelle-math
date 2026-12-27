/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.CompensationError

/-!
# Compensation from smooth spatial sections at almost every date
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
variable (L : ℕ → Layer T R) {A B C : ℝ}


def WeakSections := ∀ g : ℝ → ℝ, ContDiff ℝ ∞ g →
  ∀ᵐ z ∂box T R, Tendsto (fun n => (L n).convolve g z) atTop (𝓝 0)

theorem extend (hA : ∀ i, ∀ᵐ z ∂box T R, ‖(L i).U z‖ ≤ A)
    (h : WeakSections L) {k : ℕ → ℝ → ℝ} {g : ℝ → ℝ}
    (hk : ∀ i, ContDiff ℝ ∞ (k i)) (hm : Measurable g)
    (hb : ∀ i x, |x| ≤ 2*R → ‖k i x‖ ≤ C) (hg : ∀ x, |x| ≤ 2*R → ‖g x‖ ≤ C)
    (ht : ∀ x, Tendsto (fun i => k i x) atTop (𝓝 (g x))) :
    ∀ᵐ z ∂box T R, Tendsto (fun n => (L n).convolve g z) atTop (𝓝 0) := by
  filter_upwards [in_box,ae_all_iff.mpr (fun i => h _ (hk i)),
    Measure.quasiMeasurePreserving_fst.ae
      (ae_all_iff.mpr (fun i => Measure.ae_ae_of_ae_prod (hA i)))] with z hz hs ha
  have mg := hm.comp (measurable_const (a := z.2) |>.sub (measurable_id (α := ℝ)))
  have mk (i) := (hk i).continuous.measurable.comp
    (measurable_const (a := z.2) |>.sub (measurable_id (α := ℝ)))
  let d (i : ℕ) (y : ℝ) := |A| * ‖g (z.2-y)-k i (z.2-y)‖
  have md (i) : Measurable (d i) := measurable_const.mul (mg.sub (mk i)).norm
  have bd (i) : ∀ᵐ y ∂space R, ‖d i y‖ ≤ |A| * (C+C) := by
    filter_upwards [in_space] with y hy
    dsimp only [d]
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left ((norm_sub_le ..).trans (add_le_add
      (hg _ (width hz.2 hy)) (hb i _ (width hz.2 hy)))) (abs_nonneg _)
  have he : Tendsto (fun i => ∫ y, d i y ∂space R) atTop (𝓝 (∫ _ : ℝ, (0:ℝ) ∂space R)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => |A| * (C+C))
      (fun i => (md i).aestronglyMeasurable) (integrable_const _) bd ?_
    exact ae_of_all _ fun y => by
      simpa only [d,sub_self,norm_zero,mul_zero] using
        ((ht (z.2-y)).const_sub (g (z.2-y))).norm.const_mul |A|
  rw [integral_const,smul_zero] at he
  refine FirstMoment.Young.by_approximation fun ε hε => ?_
  obtain ⟨i,hi⟩ := (he.eventually (gt_mem_nhds hε)).exists
  refine ⟨_,_,hs i,(dist_self _).le.trans hε.le,Eventually.of_forall fun n => ?_⟩
  have hU : Integrable (fun y => (L n).U (z.1,y)) (space R) :=
    Integrable.of_bound ((L n).U.measurable.comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable _ (ha n)
  have h₀ := hU.mul_bdd mg.aestronglyMeasurable
    (in_space.mono fun y hy => hg _ (width hz.2 hy))
  have h₁ := hU.mul_bdd (mk i).aestronglyMeasurable
    (in_space.mono fun y hy => hb i _ (width hz.2 hy))
  rw [dist_eq_norm,convolve,convolve]
  erw [← integral_sub h₀ h₁]
  refine (norm_integral_le_of_norm_le
    (Integrable.of_bound (md i).aestronglyMeasurable _ (bd i)) ?_).trans hi.le
  filter_upwards [ha n] with y hy
  simp only [Function.comp_apply,d,← mul_sub,norm_mul]
  exact mul_le_mul_of_nonneg_right (hy.trans (le_abs_self _)) (norm_nonneg _)

theorem local_compensation
    (hA : ∀ i, ∀ᵐ z ∂box T R, ‖(L i).U z‖ ≤ A)
    (hB : ∀ i, ∀ᵐ z ∂box T R, ‖(L i).F z‖ ≤ B)
    (hC : ∀ i, ∀ᵐ z ∂box T R, ‖(L i).H z‖ ≤ C) (h : WeakSections L) :
    Tendsto (fun n => ∫ z, (L n).V z*(L n).U z ∂box T R) atTop (𝓝 0) := by
  refine compensated L hA hB hC (extend L hA h potential_smooth green_meas
    (fun i x hx => (potential_le i x).trans hx) ?_ potential_limit)
    (extend L hA h slope_smooth jump_meas (fun i x _ => slope_le i x)
      (fun x _ => jump_bound x) slope_limit)
  intro x hx
  exact (green_bound x hx).trans (by linarith [abs_nonneg x])

end Compensation

end
end LSV.Calibration.CIR
