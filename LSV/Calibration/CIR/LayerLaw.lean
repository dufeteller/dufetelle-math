/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.LayerSize

/-!
# Probability, conditional mean and all positive moments
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

namespace Layer
variable {ν δ y a b p d c : ℝ}

variable (hν : ν ∈ Ioo (0:ℝ) 1) (hd : δ ∈ Ioc (0:ℝ) (1/2))


include hd hν

theorem normalized (d : ℝ) : Integrable (law ν δ d) ray ∧ (∫ y, law ν δ d y ∂ray) = 1 := by
  obtain ⟨hi,hi'⟩ := mass hν.1
  obtain ⟨hj,hj'⟩ := zeroth hν.1 hd.1
  let c := tilt ν δ d
  let f := fun y => gamma ν y * shrink δ y - gamma ν y * (δ^ν*δ)
  have he : law ν δ d = fun y => (gamma ν y + f y * c) * exp (-d) := by
    funext y
    unfold law ratio mode f c
    ring
  have hf : Integrable f ray := hj.sub (hi.mul_const _)
  have hl : (∫ y, f y ∂ray) = scale ν δ := by
    unfold f
    rw [integral_sub hj (hi.mul_const _),hj',integral_mul_const,hi',scale]
    ring
  rw [he]
  refine ⟨(hi.add (hf.mul_const c)).mul_const _,?_⟩
  rw [integral_mul_const,integral_add hi (hf.mul_const c),integral_mul_const,hi',hl,
    show scale ν δ * c = exp d - 1 from mul_div_cancel₀ _ (scale_pos hd ν).ne',
    add_sub_cancel,exp_neg,mul_inv_cancel₀ (exp_pos _).ne']

theorem barycentre (d : ℝ) : Integrable (fun y => law ν δ d y*y) ray ∧
    (∫ y, law ν δ d y*y ∂ray) = ν*exp (-d) := by
  obtain ⟨hi,hi'⟩ := mean hν.1
  obtain ⟨hj,hj'⟩ := first hν.1 hd.1
  let c := tilt ν δ d
  let f := fun y => gamma ν y*y * shrink δ y - gamma ν y*y * (δ^ν*δ)
  have he : (fun y => law ν δ d y*y) =
      fun y => (gamma ν y*y + f y * c) * exp (-d) := by
    funext y
    unfold law ratio mode f c
    ring
  have hf : Integrable f ray := hj.sub (hi.mul_const _)
  have hl : (∫ y, f y ∂ray) = 0 := by
    unfold f
    rw [integral_sub hj (hi.mul_const _),hj',integral_mul_const,hi',sub_self]
  rw [he]
  refine ⟨(hi.add (hf.mul_const c)).mul_const _,?_⟩
  rw [integral_mul_const,integral_add hi (hf.mul_const c),integral_mul_const,hi',hl,
    zero_mul,add_zero]

theorem power_bound (h : |d| ≤ size ν δ) (hp : 0 ≤ p) :
    Integrable (fun y => law ν δ d y*y^p) ray ∧
    (∫ y, law ν δ d y*y^p ∂ray) ≤ 4*(Gamma (ν+p)/Gamma ν) := by
  obtain ⟨hi,hi'⟩ := moments hν.1 hp
  have hh : ∀ᵐ y ∂ray, ‖law ν δ d y * y^p‖ ≤ 4*(gamma ν y*y^p) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    obtain ⟨ha,hb⟩ := law_range hν hd h hy
    rw [Real.norm_of_nonneg (mul_nonneg ha.le (rpow_nonneg (le_of_lt hy) _)),← mul_assoc]
    exact mul_le_mul_of_nonneg_right hb (rpow_nonneg (le_of_lt hy) _)
  refine ⟨(hi.const_mul 4).mono' (by unfold law gamma ratio tilt mode shrink; fun_prop) hh,?_⟩
  have he := norm_integral_le_of_norm_le (hi.const_mul 4) hh
  rw [integral_const_mul,hi',Real.norm_eq_abs] at he
  exact (le_abs_self _).trans he

end Layer

end
end LSV.Calibration.CIR
