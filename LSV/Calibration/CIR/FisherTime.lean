/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.FisherFlow

/-!
# The time boundary term with regularization at zero density
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5.Parabolic (Field Bdd)
open scoped ContDiff
namespace Fisher
variable {T ε κ : ℝ}

variable {p X XX V Y : Field}


def raw (p X V Y : Field) (ε : ℝ) (z : ℝ × ℝ) :=
  z.1*(quotient p X ε z*X z) +
    z.1^2*(quotient p X ε z*Y z - quotient p X ε z^2*V z/2)

def info (p X : Field) (ε x t : ℝ) :=
  t^2/2*(X (t,x)*X (t,x))*(p (t,x)+ε)⁻¹

namespace Regular
variable (h : Regular T p X XX V Y) (he : 0 < ε)
include h he

theorem ac (x : ℝ) : AbsolutelyContinuousOnInterval (info p X ε x) 0 T := by
  have hc : ContDiff ℝ 1 (fun t : ℝ => t^2/2) := by fun_prop
  have hb : ContDiff ℝ 1 (fun _ : ℝ => ε) := contDiff_const
  have hu : AbsolutelyContinuousOnInterval (fun t => p (t,x)+ε) 0 T :=
    (h.dt x).1.add hb.contDiffOn.absolutelyContinuousOnInterval
  obtain ⟨K,hK⟩ := hu.exists_bound
  have hm : ContDiffOn ℝ 1 (fun t : ℝ => t⁻¹) (Icc ε K) :=
    contDiffOn_id.inv fun _ hx => (he.trans_le hx.1).ne'
  obtain ⟨L,hL⟩ := hm.exists_lipschitzOnWith one_ne_zero (convex_Icc _ _) isCompact_Icc
  have hv := hL.comp_absolutelyContinuousOnInterval
    (fun t ht => ⟨le_add_of_nonneg_left (h.positive (t,x)),(le_abs_self _).trans (hK t ht)⟩) hu
  have hx := (h.dtx x).1
  exact (hc.contDiffOn.absolutelyContinuousOnInterval.fun_mul (hx.fun_mul hx)).fun_mul hv

theorem rate (x : ℝ) : ∀ᵐ t ∂times T, deriv (info p X ε x) t = raw p X V Y ε (t,x) := by
  filter_upwards [(h.dt x).2,(h.dtx x).2] with t hp hx
  have hn := add_pos_of_nonneg_of_pos (h.positive (t,x)) he
  have hf := ((((hasDerivAt_id' t).pow 2).div_const 2).fun_mul
    (hx.fun_mul hx)).fun_mul ((hp.add_const ε).inv hn.ne')
  rw [show deriv (info p X ε x) t = _ from hf.deriv]
  simp only [raw,quotient,Pi.inv_apply,Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one]
  field_simp
  ring

theorem time_boundary (x : ℝ) : 0 ≤ ∫ t, raw p X V Y ε (t,x) ∂times T := by
  rw [← integral_congr_ae (h.rate he x),times,← intervalIntegral.integral_of_le h.horizon.le,
    (h.ac he x).integral_deriv_eq_sub]
  have hp := h.positive (T,x)
  simp only [info,zero_pow (by decide : 2 ≠ 0),zero_div,zero_mul,sub_zero,← pow_two]
  positivity

end Regular

end Fisher

end
end LSV.Calibration.CIR
