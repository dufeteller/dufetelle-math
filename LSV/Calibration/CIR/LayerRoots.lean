/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.LayerEntropy

/-!
# Interior derivatives of both square roots in the unweighted energy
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


def horizontal (ν δ d a : ℝ) := exp d * a / scale ν δ
def vertical (ν δ d : ℝ) := -tilt ν δ d * (δ⁻¹-1)
def biased (ν δ d y : ℝ) := y * law ν δ d y / (ν * exp (-d))
def dx (ν δ d a y : ℝ) := y*gamma ν y/ν*(horizontal ν δ d a*mode ν δ y) /
  (2*√(biased ν δ d y))
def dy (ν δ d y : ℝ) := exp (-y)/Gamma ν * exp (-d) *
  (-ratio ν δ d y + vertical ν δ d * shrink δ y) / (2*√(relative ν (law ν δ d) y))

theorem biased_eq (ν δ d y : ℝ) :
    biased ν δ d y = y*gamma ν y/ν * ratio ν δ d y := by
  rw [biased,law]
  have := exp_pos (-d)
  field_simp

include hν hd
theorem dx_at {D : ℝ → ℝ} {x : ℝ} (hD : HasDerivAt D a x)
    (h : |D x| ≤ size ν δ) (hy : 0 < y) :
    HasDerivAt (fun z => √(biased ν δ (D z) y)) (dx ν δ (D x) a y) x := by
  have hp := (law_range hν hd h hy).1
  have ht : HasDerivAt (fun z => tilt ν δ (D z)) (horizontal ν δ (D x) a) x :=
    (hD.exp.sub_const 1).div_const _
  have hu : HasDerivAt (fun z => biased ν δ (D z) y)
      (y*gamma ν y/ν*(horizontal ν δ (D x) a*mode ν δ y)) x := by
    simp only [biased_eq]
    exact ((ht.mul_const _).const_add 1).const_mul _
  exact hu.sqrt (div_pos (mul_pos hy hp) (mul_pos hν.1 (exp_pos _))).ne'

theorem dy_at (h : |d| ≤ size ν δ) (hy : 0 < y) :
    HasDerivAt (fun z => √(relative ν (law ν δ d) z)) (dy ν δ d y) y := by
  have hs : HasDerivAt (shrink δ) (shrink δ y * (-(δ⁻¹-1))) y := by
    unfold shrink; simpa using (((hasDerivAt_id' y).const_mul (δ⁻¹-1)).neg.exp)
  have hr : HasDerivAt (ratio ν δ d) (vertical ν δ d * shrink δ y) y := by
    convert (((hs.sub_const (δ^ν*δ)).const_mul (tilt ν δ d)).const_add 1) using 1
    · rfl
    unfold vertical
    ring
  have he : HasDerivAt (relative ν (law ν δ d))
      (exp (-y)/Gamma ν * exp (-d) * (-ratio ν δ d y + vertical ν δ d * shrink δ y)) y := by
    refine HasDerivAt.congr_of_eventuallyEq (f :=
      fun z => exp (-z)/Gamma ν * ratio ν δ d z * exp (-d)) ?_ ?_
    · convert ((((hasDerivAt_id' y).neg.exp.div_const (Gamma ν)).mul hr).mul_const (exp (-d))) using 1
      simp only [Pi.neg_apply]; ring
    exact (lt_mem_nhds hy).mono fun _ hz => relative_eq _ _ _ hz
  exact he.sqrt (mul_pos (rpow_pos_of_pos hy _) (law_range hν hd h hy).1).ne'

theorem dx_sq (h : |d| ≤ size ν δ) (hy : 0 < y) (a : ℝ) :
    4*dx ν δ d a y ^ 2 = gamma ν y*y *
      ((horizontal ν δ d a*mode ν δ y)^2 / (ν*ratio ν δ d y)) := by
  have hp : 0 < biased ν δ d y := div_pos (mul_pos hy (law_range hν hd h hy).1)
    (mul_pos hν.1 (exp_pos _))
  have hr : 0 < ratio ν δ d y := lt_of_lt_of_le (by norm_num) (ratio_range hν hd h hy).1
  have := gamma_pos hν.1 hy
  have := hν.1
  rw [dx,div_pow,mul_pow (2:ℝ),sq_sqrt hp.le,biased_eq]
  field_simp; ring

theorem dy_sq (h : |d| ≤ size ν δ) (hy : 0 < y) :
    4*y^ν*dy ν δ d y ^ 2 = gamma ν y*y *
      (exp (-d) * (-ratio ν δ d y + vertical ν δ d * shrink δ y)^2 / ratio ν δ d y) := by
  have hp : 0 < relative ν (law ν δ d) y :=
    mul_pos (rpow_pos_of_pos hy _) (law_range hν hd h hy).1
  have hr : 0 < ratio ν δ d y := lt_of_lt_of_le (by norm_num) (ratio_range hν hd h hy).1
  have := Gamma_pos_of_pos hν.1
  rw [dy,div_pow,mul_pow (2:ℝ),sq_sqrt hp.le,relative_eq _ _ _ hy,gamma,rpow_sub_one hy.ne']
  field_simp; ring

end Layer

end
end LSV.Calibration.CIR
