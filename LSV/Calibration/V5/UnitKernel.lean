/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.GradientProbe
import Mathlib.Analysis.Calculus.BumpFunction.Normed

/-!
# A one-sided smoothing kernel and its derivatives
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 650000
namespace LSV.Calibration.V5.Parabolic
noncomputable section


def bump : ContDiffBump ((1:ℝ)/2) where
  rIn := 1/8
  rOut := 1/4
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

def ψ := bump.normed volume
def ψ₁ := deriv ψ
def ψ₂ := deriv ψ₁
def ψ₃ := deriv ψ₂

theorem smooth_ψ : ContDiff ℝ ∞ ψ := bump.contDiff_normed
theorem smooth_ψ₁ : ContDiff ℝ ∞ ψ₁ := (contDiff_infty_iff_deriv.mp smooth_ψ).2
theorem smooth_ψ₂ : ContDiff ℝ ∞ ψ₂ := (contDiff_infty_iff_deriv.mp smooth_ψ₁).2

theorem kernel_support : tsupport ψ ⊆ Ioo 0 1 := by
  rw [ψ,ContDiffBump.tsupport_normed_eq]
  intro x hx
  rw [Metric.mem_closedBall,Real.dist_eq] at hx
  change |x-1/2| ≤ 1/4 at hx
  exact ⟨by linarith [(abs_le.mp hx).1],by linarith [(abs_le.mp hx).2]⟩

theorem kernel_nonneg (x : ℝ) : 0 ≤ ψ x := bump.nonneg_normed x

theorem kernel_unit : ∫ s in Icc (0:ℝ) 1, ψ s = 1 := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx =>
    image_eq_zero_of_notMem_tsupport (fun h => hx (Ioo_subset_Icc_self (kernel_support h)))]
  exact bump.integral_normed

theorem kernel_zero {s : ℝ} (hs : s ∉ Ioo (0:ℝ) 1) : ψ s = 0 ∧ ψ₁ s = 0 :=
  ⟨image_eq_zero_of_notMem_tsupport fun h => hs (kernel_support h),
   image_eq_zero_of_notMem_tsupport fun h => hs (kernel_support (tsupport_deriv_subset h))⟩

theorem kernel_budget :
    ∃ B : ℝ, 0 < B ∧ ∀ x, |ψ x| ≤ B ∧ |ψ₁ x| ≤ B ∧ |ψ₂ x| ≤ B ∧ |ψ₃ x| ≤ B := by
  have hc : HasCompactSupport ψ := bump.hasCompactSupport_normed
  obtain ⟨A,hA⟩ := smooth_ψ.continuous.bounded_above_of_compact_support hc
  obtain ⟨B,hB⟩ := smooth_ψ₁.continuous.bounded_above_of_compact_support hc.deriv
  obtain ⟨C,hC⟩ := smooth_ψ₂.continuous.bounded_above_of_compact_support hc.deriv.deriv
  obtain ⟨D,hD⟩ := (contDiff_infty_iff_deriv.mp smooth_ψ₂).2.continuous.bounded_above_of_compact_support
    hc.deriv.deriv.deriv
  refine ⟨1+|A|+|B|+|C|+|D|,by positivity,fun x => ?_⟩
  have h₀ : |ψ x| ≤ |A| := (hA x).trans (le_abs_self A)
  have h₁ : |ψ₁ x| ≤ |B| := (hB x).trans (le_abs_self B)
  have h₂ : |ψ₂ x| ≤ |C| := (hC x).trans (le_abs_self C)
  have h₃ : |ψ₃ x| ≤ |D| := (hD x).trans (le_abs_self D)
  refine ⟨?_,?_,?_,?_⟩ <;> linarith [abs_nonneg A,abs_nonneg B,abs_nonneg C,abs_nonneg D]

def kernel (h x : ℝ) (hh : 0 < h) (he : x ∈ Icc (-1:ℝ) (1-h)) : Probe where
  k y := ψ ((y-x)/h) / h
  l y := ψ₁ ((y-x)/h) / h^2
  p y := ψ₂ ((y-x)/h) / h^3
  dk y := by
    have H := ((smooth_ψ.differentiable (by simp) ((y-x)/h)).hasDerivAt.comp y
      (((hasDerivAt_id' y).sub_const x).div_const h)).div_const h
    convert H using 1
    · rfl
    unfold ψ₁
    ring
  dl y := by
    have H := ((smooth_ψ₁.differentiable (by simp) ((y-x)/h)).hasDerivAt.comp y
      (((hasDerivAt_id' y).sub_const x).div_const h)).div_const (h^2)
    convert H using 1
    · rfl
    unfold ψ₂
    ring
  cp := (smooth_ψ₂.continuous.comp ((continuous_id.sub continuous_const).div_const h)).div_const _
  left := by
    have hn := kernel_zero (s := (-1-x)/h) fun ht =>
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr he.1) hh.le).not_gt ht.1
    simp [hn]
  right := by
    have hn := kernel_zero (s := (1-x)/h) fun ht =>
      (show 1 ≤ (1-x)/h from (le_div_iff₀ hh).mpr (by linarith [he.2])).not_gt ht.2
    simp [hn]

def smooth (h : ℝ) (f : Field) : Field := fun z =>
  ∫ s in Icc (0:ℝ) 1, ψ s * f (z.1,z.2+h*s)

theorem smooth_eq (f : Field) (t x h : ℝ) (hh : 0 < h) (he : x ∈ Icc (-1:ℝ) (1-h)) :
    smooth h f (t,x) = pair (kernel h x hh he).k f t := by
  let G (y : ℝ) := ψ ((y-x)/h) / h * f (t,y)
  have hz (y : ℝ) (hy : y ∉ Icc x (x+h)) : G y = 0 := by
    have hu : (y-x)/h ∉ Ioo (0:ℝ) 1 := by
      intro hu
      exact hy ⟨by linarith [(lt_div_iff₀ hh).mp hu.1],by linarith [(div_lt_iff₀ hh).mp hu.2]⟩
    simp [G,(kernel_zero hu).1]
  change (∫ s in Icc (0:ℝ) 1, ψ s * f (t,x+h*s)) = ∫ y in space 1, G y
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (s := space 1) fun y hy =>
    hz y (fun h => hy ⟨he.1.trans h.1,h.2.trans (by linarith [he.2])⟩),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero hz,integral_Icc_eq_integral_Ioc,
    integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le zero_le_one,
    ← intervalIntegral.integral_of_le (by linarith : x ≤ x+h)]
  have he' := intervalIntegral.smul_integral_comp_add_mul (a := 0) (b := 1) G h x
  rw [mul_zero,mul_one,add_zero,smul_eq_mul,← intervalIntegral.integral_const_mul] at he'
  refine Eq.trans ?_ he'
  apply intervalIntegral.integral_congr
  intro s _
  dsimp only [G]
  rw [add_sub_cancel_left,mul_div_cancel_left₀ _ hh.ne']
  field_simp

theorem kernel_difference {F : ℝ → ℝ} (hf : Differentiable ℝ F)
    {B : ℝ} (hB : 0 < B) (hb : ∀ x, |deriv F x| ≤ B)
    {x r h d : ℝ} (hr : |x| ≤ r) (hd : 0 < d) (hdh : d ≤ h) (hh : h ≤ 1) (y : ℝ)
    {n : ℕ} (hn : n ≤ 3) :
    |F ((y-x)/h)/h^n - F ((y-0)/h)/h^n| ≤ B*r/d^4 := by
  have hp := hd.trans_le hdh
  have hr' := (abs_nonneg _).trans hr
  have hu := (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun z _ => hf z) (fun z _ => by simpa only [Real.norm_eq_abs] using hb z)
    (mem_univ ((y-0)/h)) (mem_univ ((y-x)/h))
  simp only [Real.norm_eq_abs] at hu
  rw [show (y-x)/h-(y-0)/h = -x/h by ring,abs_div,abs_neg,abs_of_pos hp] at hu
  rw [← sub_div,abs_div,abs_of_pos (pow_pos hp _)]
  refine (div_le_div_of_nonneg_right hu (by positivity)).trans ?_
  rw [← mul_div_assoc,← div_mul_eq_div_div,← pow_succ']
  have hw : d^4 ≤ h^(n+1) := (pow_le_pow_left₀ hd.le hdh 4).trans
    (pow_le_pow_of_le_one hp.le hh (by omega))
  gcongr
end

end LSV.Calibration.V5.Parabolic
