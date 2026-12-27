/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Corollaries.HalfLineRates

/-!
# Polynomial and inverse bounds for the coefficient values
-/

open MeasureTheory Set Real Filter
open scoped Topology
set_option autoImplicit false
namespace LSV.Interval.Corollaries
noncomputable section

open Powers
namespace PositiveProfile
variable {d : Model} {s : Point → ℝ} {J : Sections d s} {ν γ ω : ℝ}
  {μ : ProbabilityMeasure (ℝ × ℝ)} (H : PositiveProfile J ν γ ω) (S : Series d μ ν)

theorem nu_pos (hn : 1 < ν) : 0 < ν := by linarith

theorem poly {m : ℝ} (hm : 0 ≤ m) :
    Rate d.domain (weight S.potential) (fun w => 1+w.2.2^m) 0 :=
  (Rate.const 1).add (S.direct.power0 hm (fun _ hw => (Series.ypos hw S.half).le))

theorem shifted {m : ℝ} (hm : 0 ≤ m) :
    Rate d.domain (weight S.potential) (fun w => (1+w.2.2)^m) 0 :=
  ((Rate.const 1).add S.direct).power0 hm (fun _ hw =>
    add_nonneg zero_le_one (Series.ypos hw S.half).le)

theorem invSqrt :
    Rate d.domain (weight S.potential) (fun w => (√w.2.2)⁻¹) (1/ν*(1/2)) := by
  apply (S.inverse.power (by norm_num : (0:ℝ) ≤ 1/2)
    (fun w hw => (inv_pos.mpr (Series.ypos hw S.half)).le)).mono
  intro w hw
  rw [sqrt_eq_rpow,inv_rpow (Series.ypos hw S.half).le]

theorem recip_aux {c V A y γ : ℝ} (hc : 0 < c) (hV : 0 < V)
    (hA : 0 < A) (hy : 0 < y) (hb : c * min 1 (y^γ) / A ≤ V) :
    V⁻¹ ≤ c⁻¹*A*(1+y⁻¹^γ) := by
  have hp := rpow_pos_of_pos hy γ
  have hh : (min 1 (y^γ))⁻¹ ≤ 1+y⁻¹^γ := by
    rw [inv_rpow hy.le]
    rcases le_total 1 (y^γ) with h|h
    · rw [min_eq_left h,inv_one]
      exact le_add_of_nonneg_right (by positivity)
    rw [min_eq_right h]
    exact le_add_of_nonneg_left zero_le_one
  have hm : 0 < min 1 (y^γ) := lt_min one_pos hp
  apply ((inv_le_inv₀ hV (by positivity)).mpr hb).trans
  rw [inv_div,div_eq_mul_inv,mul_inv]
  rw [show A*(c⁻¹*(min 1 (y^γ))⁻¹) = c⁻¹*A*(min 1 (y^γ))⁻¹ by ring]
  exact mul_le_mul_of_nonneg_left hh (by positivity)

include H

theorem s_rate : Rate d.domain (weight S.potential) s 0 := by
  apply ((shifted S (by norm_num : (0:ℝ) ≤ 1/2)).scale H.C).mono
  intro w hw
  rw [abs_of_pos (H.spos hw),← sqrt_eq_rpow]
  exact (H.upper w hw).trans (le_abs_self _)

theorem s_recip : Rate d.domain (weight S.potential) (fun w => (s w)⁻¹) 0 := by
  apply ((shifted S H.lam0).divConst H.c).mono
  intro w hw
  have := H.ypos hw
  have hc := H.cpos
  rw [abs_of_pos (inv_pos.mpr (H.spos hw))]
  apply le_trans _ (le_abs_self _)
  rw [← inv_div]
  exact (inv_le_inv₀ (H.spos hw) (by positivity)).mpr (H.lower w hw)

theorem eta_rate : Rate d.domain (weight S.potential) d.eta 0 := by
  apply ((H.s_rate S).left (S.direct.power0 (by norm_num : (0:ℝ) ≤ 1/2)
    (fun _ hw => (H.ypos hw).le))).mono
  intro w hw
  rw [H.diffusion w hw,sqrt_eq_rpow]

theorem eta_recip : Rate d.domain (weight S.potential) (fun w => (d.eta w)⁻¹)
    (1/ν*(1/2)) := by
  apply ((H.s_recip S).left (invSqrt S)).mono
  intro w hw
  rw [H.diffusion w hw,mul_inv]

theorem V_rate : Rate d.domain (weight S.potential) d.V (1/ν*ω) := by
  have ha := mul_nonneg (one_div_nonneg.mpr (nu_pos H.one_lt).le) H.omega
  have hb := S.inverse.power H.omega (fun _ hw => (inv_pos.mpr (H.ypos hw)).le)
  apply ((((poly S H.v0).weaken ha).add hb).scale H.C).mono
  intro w hw
  rw [abs_of_pos (d.V_pos _ hw.1 _ _ hw.2),inv_rpow (H.ypos hw).le,← rpow_neg (H.ypos hw).le]
  exact (H.majorant _ hw).trans (le_abs_self _)

theorem V_recip : Rate d.domain (weight S.potential) (fun w => (d.V w)⁻¹) (1/ν*γ) := by
  have ha := mul_nonneg (one_div_nonneg.mpr (nu_pos H.one_lt).le) H.gamma
  have hb := S.inverse.power H.gamma (fun _ hw => (inv_pos.mpr (H.ypos hw)).le)
  apply (((shifted S H.u0).scale H.c⁻¹).left (((Rate.const 1).weaken ha).add hb)).mono
  intro w hw
  have hv := d.V_pos _ hw.1 w.2.1 _ hw.2
  have hy := H.ypos hw
  rw [abs_of_pos (inv_pos.mpr hv)]
  exact (recip_aux H.cpos hv (by positivity) hy (H.minorant w hw)).trans (le_abs_self _)

end PositiveProfile

end
end LSV.Interval.Corollaries
