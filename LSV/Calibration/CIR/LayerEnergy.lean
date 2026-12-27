/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.LayerEnvelope

/-!
# Uniform control of the unweighted energy at every price and date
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

variable {K : ℝ}


def energy (ν δ d a y : ℝ) := 4*dx ν δ d a y ^ 2 + 4*y^ν*dy ν δ d y ^ 2
def budget (ν K : ℝ) := ν*32+2*ν*(2*K^2/ν+8)

include hd hν
theorem pointwise (h : |d| ≤ size ν δ) (hk : 0 ≤ K) (ha : |a| ≤ K*size ν δ/δ)
    (hy : 0 < y) : ‖energy ν δ d a y‖ ≤
      gamma ν y*y*32 + gamma ν y*y*cost ν δ y*(2*K^2/ν+8) := by
  have hc := cost_pos hd ν y
  have hp := hν.1
  have ht := (ratio_range hν hd h hy).1
  have hr : 0 < ratio ν δ d y := by linarith
  have hu : (horizontal ν δ d a*mode ν δ y)^2 / (ν*ratio ν δ d y) ≤
      cost ν δ y*(2*K^2/ν) := by
    rw [div_le_iff₀ (by positivity)]
    apply (x_cost hν hd h hk ha hy).trans
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_left ht (show 0 ≤ K^2*cost ν δ y by positivity)]
  have he := (exp_range (by rw [abs_neg]; exact h.trans (size_le hν hd) : |-d| ≤ 1/8)).2
  have hv : exp (-d) * (-ratio ν δ d y + vertical ν δ d * shrink δ y)^2 / ratio ν δ d y ≤
      32+8*cost ν δ y := by
    rw [div_le_iff₀ hr]
    refine (mul_le_mul he (y_cost hν hd h hy) (sq_nonneg _) (by norm_num)).trans ?_
    nlinarith
  have hg := mul_pos (gamma_pos hp hy) hy
  rw [energy,Real.norm_of_nonneg (by positivity),dx_sq hν hd h hy,dy_sq hν hd h hy,← mul_add]
  exact (mul_le_mul_of_nonneg_left (add_le_add hu hv) hg.le).trans (by ring_nf; exact le_rfl)

theorem energy_bound (h : |d| ≤ size ν δ) (hk : 0 ≤ K) (ha : |a| ≤ K*size ν δ/δ) :
    Integrable (energy ν δ d a) ray ∧ (∫ y, energy ν δ d a y ∂ray) ≤ budget ν K := by
  obtain ⟨hi,hi'⟩ := cost_mass hd hν.1
  obtain ⟨hj,hj'⟩ := mean hν.1
  let c := 2*K^2/ν+8
  have hh : ∀ᵐ y ∂ray, ‖energy ν δ d a y‖ ≤
      gamma ν y*y*32 + gamma ν y*y*cost ν δ y*c :=
    (ae_restrict_mem measurableSet_Ioi).mono fun _ hy => pointwise hν hd h hk ha hy
  have hf : Integrable (fun y => gamma ν y*y*32 + gamma ν y*y*cost ν δ y*c) ray :=
    (hj.mul_const _).add (hi.mul_const _)
  have hm : Measurable (energy ν δ d a) := by
    unfold energy dx dy biased relative law gamma ratio tilt mode shrink
    fun_prop
  refine ⟨hf.mono' hm.aestronglyMeasurable hh,?_⟩
  have he := norm_integral_le_of_norm_le hf hh
  rw [integral_add (hj.mul_const _) (hi.mul_const _),integral_mul_const,integral_mul_const,
    hi',hj',Real.norm_eq_abs] at he
  exact (le_abs_self _).trans he

end Layer

end
end LSV.Calibration.CIR
