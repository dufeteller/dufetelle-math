/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.Gibbs
import LSV.Calibration.V5.WeightedHolder

/-!
# A two-function application of the scalar mixture inequality on the half-line
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

namespace Slice
variable (S : Slice)

theorem measurable_u : Measurable S.u := measurable_const.mul (S.raw_measurable _)

/-- Jensen's inequality for the perspective |g|^p/q^(p-1) against
the unnormalized weighted density. The majorant need only hold on the ray. -/
theorem perspective {f V : ℝ → ℝ} {p : ℝ} (hp : 1 < p)
    (hf : Measurable f) (hi : Integrable V ray)
    (h : ∀ y > 0, |f y|^p/(S.mode.w y)^(p-1) * S.u y ≤ V y) :
    |∫ y, S.u y * f y ∂ray|^p / S.L^(p-1) ≤ ∫ y, V y ∂ray := by
  let q := (Ioi (0:ℝ)).piecewise (fun y => S.mode.w y * S.u y) (fun _ => 1)
  have hm : Measurable q := Measurable.piecewise measurableSet_Ioi
    (S.mode.measurable.mul S.measurable_u) measurable_const
  have he : q =ᵐ[ray] fun y => S.mode.w y * S.u y :=
    (ae_restrict_mem measurableSet_Ioi).mono (fun _ hy => piecewise_eq_of_mem _ _ _ hy)
  have hq : ∀ y, 0 < q y := by
    intro y
    unfold q
    rw [Set.piecewise]
    split
    · rename_i hy
      exact mul_pos (S.mode.bounds hy).1 (S.u_pos hy)
    exact one_pos
  have hL : (∫ y, q y ∂ray) = S.L := (integral_congr_ae he).trans S.mean_weight
  have hu := V5.mixture_holder hp hm hq (S.weighted_integrable.congr he.symm)
    (hL.symm ▸ S.L_pos) (S.measurable_u.mul hf)
  rw [hL] at hu
  have hh (y : ℝ) (hy : 0 < y) : 0 ≤ V y :=
    (mul_nonneg (div_nonneg (rpow_nonneg (abs_nonneg _) _)
      (rpow_nonneg (S.mode.bounds hy).1.le _)) (S.u_pos hy).le).trans (h y hy)
  have hv : 0 ≤ᵐ[ray] V := (ae_restrict_mem measurableSet_Ioi).mono fun y hy => hh y hy
  apply (ENNReal.ofReal_le_ofReal_iff (integral_nonneg_of_ae hv)).mp
  rw [ofReal_integral_eq_lintegral_ofReal hi hv]
  refine hu.trans (lintegral_mono_ae ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioi,he] with y hy hey
  have hw := (S.mode.bounds hy).1
  have hs := S.u_pos hy
  apply ENNReal.ofReal_le_ofReal
  rw [hey,Pi.mul_apply,abs_mul,abs_of_pos hs,mul_rpow hs.le (abs_nonneg _),mul_rpow hw.le hs.le,
    rpow_sub_one hs.ne' p]
  apply le_trans _ (h y hy)
  have h₁ := rpow_pos_of_pos hs p
  have h₂ := rpow_pos_of_pos hw (p-1)
  exact le_of_eq (by field_simp)

end Slice
end
end LSV.Calibration.CIR
