/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.Barrier
import LSV.Calibration.CIR.Plain

/-!
# Absolute control of the smooth de la Vallée Poussin drift
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

namespace Plain.Scales
variable (S : Scales) (P : Parameters)

theorem absolute :
    ∃ C : ℝ, ∀ y > 0, |P.generator y (S.first y) (S.second y)| ≤ C * (1+Weighted.R 0 2 y) := by
  obtain ⟨B,hB,h⟩ := S.curvature_bound
  obtain ⟨D,hD⟩ := S.drift_bound P
  have hk := P.hk
  have ht := P.ht
  have hl := log_pos (by norm_num : (1:ℝ) < 2)
  refine ⟨|D| + P.κ*(2+(log 2)⁻¹) + P.σ^2/2*B,fun y hy => ?_⟩
  have hf : y*S.first y ≤ (2+(log 2)⁻¹)*(1+y^2) := by
    have hu : S.first y ≤ 2+y*(log 2)⁻¹ := by
      rw [← div_eq_mul_inv]
      exact (S.slope_log hy.le).trans (add_le_add le_rfl
        (div_le_div_of_nonneg_right (by linarith [log_le_sub_one_of_pos (by positivity : 0 < 1+y)]) hl.le))
    linarith only [mul_le_mul_of_nonneg_left hu hy.le,sq_nonneg (y-1),
      sq_nonneg y,inv_pos.mpr hl]
  have hc : -B ≤ y*S.second y := (abs_le.mp (h y hy.le)).1
  have hn : 0 ≤ P.κ*P.θ*S.first y :=
    mul_nonneg (mul_pos hk ht).le (by linarith [S.slope_lower y])
  have hg : -(P.κ*(2+(log 2)⁻¹)*(1+y^2) + P.σ^2/2*B) ≤
      P.generator y (S.first y) (S.second y) := by
    rw [Parameters.generator,Parameters.drift]
    linarith only [mul_le_mul_of_nonneg_left hf hk.le,hn,
      mul_le_mul_of_nonneg_left hc (sq_nonneg P.σ)]
  rw [Weighted.R,neg_zero,rpow_zero,rpow_two]
  have h₁ : 0 ≤ |D| * (1+(1+y^2)) := by positivity
  have h₂ : 0 ≤ P.κ*(2+(log 2)⁻¹) := by positivity
  have h₃ : 0 ≤ P.σ^2/2*B*(1+y^2) := by positivity
  have h₄ : D ≤ |D| * (1+(1+y^2)) :=
    (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) (by nlinarith))
  have h₅ : 0 ≤ (P.κ*(2+(log 2)⁻¹) + P.σ^2/2*B)*(1+(1+y^2)) := by positivity
  exact abs_le.mpr ⟨by linarith only [hg,h₁,h₂,h₃],by linarith only [hD y hy.le,h₄,h₅]⟩

def barrier : Barrier P S.potential where
  slope := S.first
  curvature := S.second
  first := fun y _ => S.derivative y
  second := fun y _ => S.derivative₂ y
  measurable := by
    have he : deriv S.U = S.first := funext fun y => (S.derivative y).deriv
    have hd : deriv S.first = S.second := funext fun y => (S.derivative₂ y).deriv
    have h₁ := (contDiff_infty_iff_deriv.mp S.smooth).2
    rw [he] at h₁
    have h₂ := (contDiff_infty_iff_deriv.mp h₁).2
    rw [hd] at h₂
    have hm := h₁.continuous
    have hn := h₂.continuous
    unfold Parameters.generator Parameters.drift
    fun_prop
  growth := by
    obtain ⟨C,h⟩ := S.absolute P
    exact ⟨0,2,C,P.positive,by norm_num,h⟩

end Plain.Scales

end
end LSV.Calibration.CIR
