/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.Mellin

/-!
# Two exact gamma moments of an exponential boundary layer
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

namespace Layer
variable {ν δ y a b p d c : ℝ}


def gamma (ν y : ℝ) := y^(ν-1)*exp (-y)/Gamma ν

def shrink (δ y : ℝ) := exp (-((δ⁻¹-1)*y))

theorem gamma_pos (hν : 0 < ν) (hy : 0 < y) : 0 < gamma ν y :=
  div_pos (by positivity) (Gamma_pos_of_pos hν)

theorem shrink_range (hd : δ ∈ Ioc (0:ℝ) 1) (hy : 0 < y) :
    shrink δ y ∈ Ioc (0:ℝ) 1 := by
  refine ⟨exp_pos _,exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ?_ hy.le))⟩
  exact sub_nonneg.mpr (one_le_inv₀ hd.1 |>.mpr hd.2)

theorem mixed (hν : 0 < ν) (hd : 0 < δ) (hp : 0 ≤ p) :
    Integrable (fun y => gamma ν y * y^p * shrink δ y) ray ∧
    (∫ y, gamma ν y * y^p * shrink δ y ∂ray) = δ^(ν+p)*Gamma (ν+p)/Gamma ν := by
  have hh : (fun y => gamma ν y * y^p * shrink δ y) =ᵐ[ray]
      fun y => y^(ν+p-1)*exp (-(δ⁻¹*y))/Gamma ν := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hu : 0 < y := hy
    rw [gamma,shrink,show ν+p-1 = ν-1+p by ring,rpow_add hu,
      show -(δ⁻¹*y) = -y + -((δ⁻¹-1)*y) by ring,exp_add]
    ring
  have h := add_pos_of_pos_of_nonneg hν hp
  refine ⟨(integrable_congr hh).mpr
    ((HestonPreparation.gamma_scaled_integrable _ _ h (inv_pos.mpr hd)).div_const _),?_⟩
  rw [integral_congr_ae hh,integral_div]
  unfold ray
  rw [integral_rpow_mul_exp_neg_mul_Ioi h (inv_pos.mpr hd),one_div,inv_inv]

theorem moments (hν : 0 < ν) (hp : 0 ≤ p) :
    Integrable (fun y => gamma ν y * y^p) ray ∧
    (∫ y, gamma ν y * y^p ∂ray) = Gamma (ν+p)/Gamma ν := by
  simpa [shrink] using mixed hν one_pos hp

theorem first (hν : 0 < ν) (hd : 0 < δ) :
    Integrable (fun y => gamma ν y * y * shrink δ y) ray ∧
    (∫ y, gamma ν y * y * shrink δ y ∂ray) = ν*(δ^ν*δ) := by
  have hh := mixed hν hd (show (0:ℝ) ≤ 1 from zero_le_one)
  rw [Gamma_add_one hν.ne',rpow_add hd,rpow_one] at hh
  simp only [rpow_one] at hh
  refine ⟨hh.1,hh.2.trans ?_⟩
  have := Gamma_pos_of_pos hν
  field_simp

theorem zeroth (hν : 0 < ν) (hd : 0 < δ) :
    Integrable (fun y => gamma ν y * shrink δ y) ray ∧
    (∫ y, gamma ν y * shrink δ y ∂ray) = δ^ν := by
  simpa [mul_div_cancel_right₀ _ (Gamma_pos_of_pos hν).ne'] using mixed hν hd le_rfl

theorem mass (hν : 0 < ν) : Integrable (gamma ν) ray ∧ (∫ y, gamma ν y ∂ray) = 1 := by
  simpa [shrink] using zeroth hν one_pos

theorem mean (hν : 0 < ν) : Integrable (fun y => gamma ν y * y) ray ∧
    (∫ y, gamma ν y*y ∂ray) = ν := by simpa [shrink] using first hν one_pos

end Layer

end
end LSV.Calibration.CIR
