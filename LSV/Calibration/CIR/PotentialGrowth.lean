/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.Growth

/-!
# Polynomial bounds for both barriers and their first two derivatives
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

structure Barrier.Polynomial {P : Parameters} {U : Potential} (B : Barrier P U) : Prop where
  value : U.mode.Growth U.U
  first : U.mode.Growth B.slope
  second : U.mode.Growth B.curvature

open Mode.Growth (const shifted weighted_power)

theorem Weighted.polynomial (P : Parameters) {α b : ℝ} (hα : 0 < α)
    (ha : α < min P.ν 1) (hb : 2 ≤ b) :
    (Weighted.barrier P hα ha hb).Polynomial where
  value := ((const 2).add (shifted (p := b) (by linarith))).sub (weighted_power (1-α))
  first := ((const b).mul (shifted (p := b-1) (by linarith))).sub
    ((const (1-α)).mul (weighted_power (-α)))
  second := ((const (b*(b-1))).mul (shifted (p := b-1-1) (by linarith))).add
    ((const ((1-α)*α)).mul (weighted_power (-α-1)))

namespace Plain.Scales
variable (S : Scales)

theorem derivative_continuous : Continuous S.first ∧ Continuous S.second := by
  have he : deriv S.U = S.first := funext fun y => (S.derivative y).deriv
  have hd : deriv S.first = S.second := funext fun y => (S.derivative₂ y).deriv
  have h₁ := (contDiff_infty_iff_deriv.mp S.smooth).2
  rw [he] at h₁
  have h₂ := (contDiff_infty_iff_deriv.mp h₁).2
  rw [hd] at h₂
  exact ⟨h₁.continuous,h₂.continuous⟩

theorem derivative_bound {y : ℝ} (hy : 0 ≤ y) :
    ‖S.first y‖ ≤ 2+y/log 2 := by
  rw [Real.norm_of_nonneg (by linarith [S.slope_lower y] : 0 ≤ S.first y)]
  exact (S.slope_log hy).trans (add_le_add le_rfl (div_le_div_of_nonneg_right
    (by linarith [log_le_sub_one_of_pos (by positivity : 0 < 1+y)])
    (log_nonneg (by norm_num))))

theorem polynomial (P : Parameters) : (S.barrier P).Polynomial := by
  have hl := log_pos (by norm_num : (1:ℝ) < 2)
  have hg : Mode.plain.Growth (fun y => 2+y/log 2) :=
    (const _).add (Mode.Growth.id.div_const _)
  constructor
  · have hh := (const ‖S.U 0‖).add (hg.mul Mode.Growth.id)
    obtain ⟨n,C,hC,h⟩ := hh.bound
    refine ⟨S.continuous.measurable,n,C,hC,fun y hy => ?_⟩
    have hu : ‖S.U y-S.U 0‖ ≤ (2+y/log 2)*‖y-0‖ :=
      (convex_Icc 0 y).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun z _ => (S.derivative z).hasDerivWithinAt)
        (fun z hz => (S.derivative_bound hz.1).trans
          (add_le_add le_rfl (div_le_div_of_nonneg_right hz.2 hl.le)))
        (left_mem_Icc.mpr hy.le) (right_mem_Icc.mpr hy.le)
    rw [sub_zero,Real.norm_of_nonneg hy.le] at hu
    change ‖S.U y‖ ≤ C*Mode.plain.radius y^n
    exact (norm_le_norm_sub_add (S.U y) (S.U 0)).trans
      ((by linarith only [hu] : ‖S.U y-S.U 0‖ + ‖S.U 0‖ ≤ ‖S.U 0‖ + (2+y/log 2)*y).trans
        ((le_abs_self _).trans (h y hy)))
  · obtain ⟨n,C,hC,h⟩ := hg.bound
    exact ⟨S.derivative_continuous.1.measurable,n,C,hC,fun y hy =>
      (S.derivative_bound hy.le).trans ((le_abs_self _).trans (h y hy))⟩
  · obtain ⟨B,hB,h⟩ := S.curvature_bound
    obtain ⟨K,hK⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
      S.derivative_continuous.2.continuousOn
    apply Mode.Growth.bounded S.derivative_continuous.2.measurable (K := max K B)
    intro y hy
    rcases le_total y 1 with hh|hh
    · exact (hK y ⟨hy.le,hh⟩).trans (le_max_left ..)
    have he := h y hy.le
    rw [norm_mul,Real.norm_of_nonneg hy.le] at he
    exact ((le_mul_of_one_le_left (norm_nonneg _) hh).trans he).trans (le_max_right ..)

end Plain.Scales

end
end LSV.Calibration.CIR
