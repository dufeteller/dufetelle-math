/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.PriceMixture

/-!
# Common strictly positive lower bounds on compact price strips
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5.Parabolic (Field)
open LSV.Interval (SectionDerivative)
namespace Regularization
variable {a : Field} {T r x y t : ℝ} (H : V5.Elliptic a T)

open V5 (start Transitions PriceEquation)
open LSV.Interval (PriceDensity)
variable {c C δ R : ℝ} {Q : ℝ → ProbabilityMeasure ℝ} (q : PriceDensity T Q)


def floorKernel (c C T δ R x : ℝ) := c/√T*exp (-(C*(|x|+R)^2/δ))

theorem floor_positive (hc : 0 < c) (hT : 0 < T) (C δ R x : ℝ) :
    0 < floorKernel c C T δ R x := by unfold floorKernel; positivity

theorem floor_integral (hc : 0 < c) (hC : 0 < C) (hT : 0 < T) (hδ : 0 < δ)
    (R : ℝ) (ν : ProbabilityMeasure ℝ) :
    Integrable (floorKernel c C T δ R) (ν : Measure ℝ) ∧
    0 < (∫ x, floorKernel c C T δ R x ∂(ν : Measure ℝ)) := by
  let f := floorKernel c C T δ R
  have hp (x : ℝ) : 0 < f x := floor_positive hc hT _ _ _ _
  have hi : Integrable f (ν : Measure ℝ) := by
    refine (integrable_const (c/√T)).mono' (by unfold f floorKernel; fun_prop) (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (hp x).le]
    exact mul_le_of_le_one_right (by positivity) (exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
  refine ⟨hi,?_⟩
  change 0 < ∫ x, f x ∂(ν : Measure ℝ)
  rw [integral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun x => (hp x).le) hi,
    show Function.support f = univ from eq_univ_of_forall (fun x => (hp x).ne'),measure_univ]
  exact one_pos

theorem point_lower (h : Transitions a T c C) (hδ : 0 < δ) (ht : t ∈ Icc δ T)
    (hy : |y| ≤ R) (x : ℝ) : floorKernel c C T δ R x ≤ start a x (t,y) := by
  have hs := hδ.trans_le ht.1
  have hx := (abs_sub x y).trans (add_le_add le_rfl hy)
  have hc := h.hc
  have hC := h.hC
  apply le_trans _ (point_bounds h ⟨hs,ht.2⟩ x y).1
  rw [floorKernel,neg_mul,neg_div,← sq_abs (x-y)]
  have he : C*|x-y|^2/t ≤ C*(|x|+R)^2/δ := by gcongr; exact ht.1
  exact mul_le_mul (div_le_div_of_nonneg_left hc.le (by positivity) (sqrt_le_sqrt ht.2))
    (exp_le_exp.mpr (neg_le_neg he)) (exp_pos _).le (by positivity)

include H in
theorem lower (hQ : PriceEquation a T Q) (h : Transitions a T c C)
    (hδ : 0 < δ) (ht : t ∈ Icc δ T) (hy : |y| ≤ R) :
    (∫ x, floorKernel c C T δ R x ∂(Q 0 : Measure ℝ)) ≤ q.q (t,y) := by
  have hs : t ∈ Ioc 0 T := ⟨hδ.trans_le ht.1,ht.2⟩
  rw [mixture H q hQ hs]
  exact integral_mono (floor_integral h.hc h.hC (hs.1.trans_le ht.2) hδ R (Q 0)).1
    (mixture_int h H.measurable hs (Q 0) y) (point_lower h hδ ht hy)

end Regularization

end
end LSV.Calibration.CIR
