/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.CouplingRoots

/-!
# Horizontal cancellation and the vertical score of the thin gamma layer
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5.Parabolic (Field Pt)
open Layer (gamma shrink gamma_pos)
open Wave (base base_pos cut cut_range)
namespace Coupling
variable {ν δ a b d s r t x y p B K : ℝ}

variable (hν : ν ∈ Ioc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1)


include hν ht

theorem x_bound (hk : 0 ≤ K) (hK : ∀ x, |deriv cut x| ≤ K) (x : ℝ) (hy : 0 < y) :
    ratio ν t x y / norm t x * H ν t x y^2 ≤
      512 * expense K t * (layer ν t y + width t^2) := by
  let R := ratio ν t x y
  let N := norm t x
  let E := layer ν t y
  let δ := width t
  let A := expense K t
  have hr : 1/2 ≤ R := ratio_pos hν ht x hy
  have hn : 1/2 ≤ N := (norm_range ht x).1
  have hr' : 0 < R := by linarith
  have hn' : 0 < N := by linarith
  have he : 0 < E := layer_pos _ _ _
  have ha : 0 ≤ A := expense_nonneg _ _
  have hd : 0 < δ := (width_small t).1
  have hu : pulse t x*E ≤ 64*R := by
    have hh : 1/2+pulse t x/64*E ≤ R := ratio_lower hν ht x hy
    linarith
  have hh : pulse t x*(E-δ)^2 ≤ R*(64*(E+δ^2)) := by
    have hl := mul_le_mul_of_nonneg_left (show (E-δ)^2 ≤ E^2+δ^2 by nlinarith)
      (pulse_pos t x)
    have hv : pulse t x ≤ 64*R := by linarith [pulse_le t x]
    linarith only [hl,mul_le_mul_of_nonneg_right hu he.le,mul_le_mul_of_nonneg_right hv (sq_nonneg δ)]
  have hc : change t x^2*(E-δ)^2 ≤ A*(R*(64*(E+δ^2))) :=
    (mul_le_mul_of_nonneg_right (change_bound hk hK t x) (sq_nonneg _)).trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hh ha)
  have hz : (1/2:ℝ)^3 ≤ N^3 := pow_le_pow_left₀ (by norm_num) hn 3
  change R/N * (change t x*(E-δ)/(R*N))^2 ≤ 512*A*(E+δ^2)
  rw [show R/N*(change t x*(E-δ)/(R*N))^2 =
    change t x^2*(E-δ)^2/(R*N^3) by field_simp,div_le_iff₀ (by positivity)]
  exact hc.trans (by
    linarith only [mul_le_mul_of_nonneg_left hz (show 0 ≤ 512*A*(E+δ^2)*R by positivity)])

theorem y_bound (x : ℝ) (hy : 0 < y) :
    ratio ν t x y * g ν t x y^2 ≤ 4 + 4*layer ν t y/width t^2 := by
  let R := ratio ν t x y
  let E := layer ν t y
  let δ := width t
  let c := weight t x
  have hr : 0 < R := ratio_strict hν ht x hy
  have he : 0 < E := layer_pos _ _ _
  have hd : 0 < δ := (width_small t).1
  have hd' : δ ≤ 1 := (width_small t).2.trans (by norm_num)
  have hw : |c| ≤ 1 := (weight_abs ht x).trans (by norm_num)
  have hu : R ≤ 2+E := by
    change 1-c+c*E ≤ _
    nlinarith [(abs_le.mp hw).1,(abs_le.mp hw).2]
  have hl : |c| *E ≤ R := weight_layer hν ht x hy
  have hh : (c*E)^2 ≤ E*R := by
    rw [← sq_abs,abs_mul,abs_of_pos he,pow_two]
    exact mul_le_mul (mul_le_of_le_one_left he.le hw) hl (by positivity) he.le
  let q := c*(δ⁻¹-1)*E/R
  have hk : R*q^2 ≤ E/δ^2 := by
    have hm : (1-δ)^2 ≤ 1 := by nlinarith
    have hz : R*q^2 = (c*E)^2*(1-δ)^2 / (R*δ^2) := by
      unfold q
      field_simp
    rw [hz,div_le_iff₀ (by positivity)]
    exact ((mul_le_of_le_one_right (sq_nonneg _) hm).trans hh).trans (by field_simp; exact le_rfl)
  have hv : E ≤ E/δ^2 := le_div_self he.le (by positivity) (pow_le_one₀ hd.le hd')
  change R*(-1-q)^2 ≤ 4 + 4*E/δ^2
  rw [mul_div_assoc]
  linarith only [hu,hk,hv,mul_nonneg hr.le (sq_nonneg (1-q))]

end Coupling

end
end LSV.Calibration.CIR
