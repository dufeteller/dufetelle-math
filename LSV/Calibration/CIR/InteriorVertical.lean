/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.InteriorScalar

/-!
# Vertical coercivity for the mollified price primitive
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section


namespace InteriorDensity
open Compensation (space)
open scoped ContDiff
variable {R T c K x y t : ℝ} {u v f g : ℝ → ℝ}


def allowance (R c K : ℝ) := ∫ _ : ℝ, K^2/(4*c) ∂space R

theorem vertical (hR : 0 ≤ R) (hc : 0 < c) {p w e : ℝ → ℝ}
    (hu : Continuous u) (hv : Continuous v) (hf : Continuous f) (hg : Continuous g)
    (hp : Continuous p) (hw : Continuous w) (he : Continuous e)
    (du : ∀ y, HasDerivAt u (f y) y) (dv : ∀ y, HasDerivAt v (g y) y)
    (hl : u (-R) = 0) (hr : u R = 0) (hn : ∀ y, 0 ≤ e y)
    (hb : (∫ y, e y ∂space R) ≤ K)
    (h : ∀ y, u y*w y - u y*g y - f y*v y ≤
      (1-c)*p y - c*f y^2 + u y*e y) :
    (∫ y, u y*w y ∂space R) ≤ (1-c)*(∫ y, p y ∂space R) + allowance R c K := by
  let m := ∫ y, |f y| ∂space R
  have hm : 0 ≤ m := integral_nonneg (fun _ => abs_nonneg _)
  have he' : (∫ y, u y*e y ∂space R) ≤ K*m := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hb hm)
    rw [← integral_mul_const]
    refine integral_mono_ae (finite (hu.mul he)) ((finite he).mul_const m) ?_
    filter_upwards [Compensation.in_space] with y hy
    exact (mul_le_mul_of_nonneg_right (height hf du hl hy) (hn y)).trans_eq (mul_comm ..)
  have ht : (∫ y, u y*w y - u y*g y - f y*v y ∂space R) ≤
      ∫ y, (1-c)*p y - c*f y^2 + u y*e y ∂space R :=
    integral_mono (finite (((hu.mul hw).sub (hu.mul hg)).sub (hf.mul hv)))
      (finite (((continuous_const.mul hp).sub (continuous_const.mul (hf.pow 2))).add (hu.mul he))) h
  erw [integral_sub (finite ((hu.mul hw).sub (hu.mul hg))) (finite (hf.mul hv)),
    integral_sub (finite (hu.mul hw)) (finite (hu.mul hg)),parts hR hf hg du dv hl hr,
    integral_add (finite ((continuous_const.mul hp).sub (continuous_const.mul (hf.pow 2))))
      (finite (hu.mul he)),integral_sub ((finite hp).const_mul _) ((finite (hf.pow 2)).const_mul _),
    integral_const_mul,integral_const_mul] at ht
  have hcost : K*m ≤ c*(∫ y, f y^2 ∂space R) + allowance R c K := by
    simpa only [abs_one,mul_one,one_pow] using! cost (R := R) hc hf K 1
  simp only [Pi.mul_apply,Pi.pow_apply] at ht
  linarith only [ht,hcost,he']

theorem coupled (hc : 0 < c) {r v b d h e s l : ℝ}
    (hp : 0 ≤ r*v) (hm : b^2 ≤ (1-2*c)^2*(r*v)) (hs : 2*c ≤ 1)
    (hd : d^2 ≤ c*x*e) (hx : 0 ≤ x) :
    x*(l+h) - x*l - s*(s-2*(b+d)) ≤
      (1-c)*(r*v) - c*s^2 + x*(e+|h|) := by
  have hb : 2*s*b ≤ (1-2*c)*((s)^2+r*v) := by
    by_cases hz : 1-2*c = 0
    · rw [hz] at hm ⊢
      have hb : b = 0 := by nlinarith
      simp [hb]
    apply le_of_mul_le_mul_left _ (lt_of_le_of_ne (sub_nonneg.mpr hs) (Ne.symm hz))
    nlinarith only [hm,sq_nonneg ((1-2*c)*s-b)]
  have he : 2*s*d ≤ c*(s)^2+x*e := by
    apply le_of_mul_le_mul_left _ hc
    nlinarith only [hd,sq_nonneg (c*s-d)]
  nlinarith only [he,hb,mul_le_mul_of_nonneg_left (le_abs_self h) hx,mul_nonneg hc.le hp]

end InteriorDensity


end
end LSV.Calibration.CIR
