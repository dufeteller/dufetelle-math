/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.MorreyPower

/-!
# Local gradient mass in a backward rectangle
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5.Parabolic
namespace Morrey
variable {U : Flow} {a b c d t x y h r s M K : ℝ}


variable {B C : ℝ}

theorem local_mass (hs : s ∈ Ico (1/2:ℝ) 1) (hb : 0 < B)
    (hu : (∫ z in cylinder (1/4), |U.g z|^exponent s) ≤ C*B^exponent s)
    (hx : x ∈ space (1/8)) (hy : y ∈ space (1/8)) (hh : 0 < h) (he : y-x = h) :
    (∫ z in cell h x y, |U.g z|) ≤ h^2 * ((1+C)*B*h^s) := by
  let p := exponent s
  have hp := one_pos.trans_le (exponent_pos hs)
  have hc : Continuous (fun z => |U.g z|^p) :=
    U.cg.abs.rpow_const (fun _ => Or.inr hp.le)
  have hi : IntegrableOn (fun z => |U.g z|^p) (cylinder (1/4)) :=
    hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hm := cell_subset hx hy hh he
  have ht := (setIntegral_mono_set hi (ae_of_all _ fun _ => by positivity)
    (ae_of_all _ fun _ hz => hm hz)).trans hu
  let := cell_finite h x y
  have hj : IntegrableOn (fun z => |U.g z|) (cell h x y) :=
    (U.bg.integrable measurable_id).abs
  have hz := (((hi.mono_set hm).const_mul (h^3)).div_const (B^p))
  have hk := integral_mono (hj.const_mul h)
    (((integrable_const (1:ℝ)).fun_add hz).const_mul (B*h^s))
    (fun z => scaled_power hs hh hb (U.g z))
  rw [integral_const_mul,integral_const_mul,integral_add (integrable_const _) hz,
    setIntegral_const,cell_volume hh he,smul_eq_mul,integral_div,integral_const_mul] at hk
  apply le_of_mul_le_mul_left _ hh
  refine hk.trans ?_
  have h₁ := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left ht (pow_nonneg hh.le 3)) (rpow_nonneg hb.le p)
  refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl h₁) (by positivity)).trans_eq ?_
  have hv : 0 < B^p := by positivity
  change B*h^s*(h^3*1+h^3*(C*B^p)/B^p) = _
  field_simp

theorem height_term (hs : s ≤ 1) (hh : 0 < h) (hu : h ≤ 1) (hb : 0 < B) :
    h^3*B ≤ h^2*(B*h^s) := by
  have hx : h ≤ h^s := by simpa using rpow_le_rpow_of_exponent_ge hh hu hs
  rw [pow_succ,mul_assoc,mul_comm B]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hx hb.le) (sq_nonneg _)

end Morrey

end
end LSV.Calibration.CIR
