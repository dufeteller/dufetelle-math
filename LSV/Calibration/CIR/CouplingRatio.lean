/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.CouplingCentre

/-!
# Pointwise lower bounds at and below the critical index one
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


def layer (ν t y : ℝ) := relative ν (width t) y
def ratio (ν t x y : ℝ) := 1-weight t x + weight t x * layer ν t y
def norm (t x : ℝ) := 1-weight t x + weight t x * width t
def U (ν : ℝ) (z : Pt) (y : ℝ) := gamma ν y * ratio ν z.1 z.2 y
def M (ν t x : ℝ) := ν * norm t x

theorem layer_pos (ν t y : ℝ) : 0 < layer ν t y := relative_pos (width_small t).1 _ _

theorem law_eq (ν t x y : ℝ) : U ν (t,x) y =
    (1-weight t x)*gamma ν y + weight t x*thin ν (width t) y := by
  unfold U ratio thin layer
  ring

theorem U_meas (ν : ℝ) : Measurable (Function.uncurry (U ν)) := by
  have hw : Measurable (fun z : Pt × ℝ => weight z.1.1 z.1.2) := weight_meas.comp measurable_fst
  have hh := width_meas
  unfold Function.uncurry U ratio layer relative Layer.gamma Layer.shrink
  fun_prop

include ht
theorem weight_abs (x : ℝ) : |weight t x| ≤ 1/16 :=
  abs_le.mpr ⟨by linarith [(weight_range ht x).1,(width_small t).2],(weight_range ht x).2⟩

theorem norm_range (x : ℝ) : norm t x ∈ Icc (1/2:ℝ) 2 := by
  have hh := abs_le.mp (weight_abs ht x)
  obtain ⟨hl,hu⟩ := width_small t
  unfold norm
  constructor <;> nlinarith [hh.1,hh.2]

include hν
theorem M_range (x : ℝ) : M ν t x ∈ Icc (ν/2) (2*ν) := by
  have hh := norm_range ht x
  unfold M
  constructor <;> nlinarith [hh.1,hh.2,hν.1]

omit ht in
theorem layer_bound (t : ℝ) (hy : 0 < y) : width t * layer ν t y ≤ 1 := by
  obtain ⟨hl,hu⟩ := width_small t
  have hd : width t ≤ 1 := by linarith
  have he := rpow_le_rpow_of_exponent_ge hl hd hν.2
  rw [rpow_one] at he
  rw [layer,relative,← mul_div_assoc,div_le_iff₀ (by positivity),one_mul]
  exact (mul_le_of_le_one_right hl.le (Layer.shrink_range ⟨hl,hd⟩ hy).2).trans he

theorem ratio_lower (x : ℝ) (hy : 0 < y) :
    1/2 + pulse t x/64 * layer ν t y ≤ ratio ν t x y := by
  have he := mul_le_mul_of_nonneg_right (average_range ht).2 (layer_pos ν t y).le
  have hw := (weight_range ht x).2
  rw [ratio,weight]
  unfold weight at hw
  linarith only [hw,he,layer_bound hν t hy]

theorem ratio_pos (x : ℝ) (hy : 0 < y) : 1/2 ≤ ratio ν t x y :=
  (le_add_of_nonneg_right (mul_nonneg (div_nonneg (pulse_pos _ _) (by norm_num))
    (layer_pos _ _ _).le)).trans (ratio_lower hν ht x hy)

theorem U_pos (x : ℝ) (hy : 0 < y) : 0 < U ν (t,x) y :=
  mul_pos (gamma_pos hν.1 hy) (lt_of_lt_of_le (by norm_num) (ratio_pos hν ht x hy))

theorem weight_layer (x : ℝ) (hy : 0 < y) :
    |weight t x| * layer ν t y ≤ ratio ν t x y := by
  have hi := layer_pos ν t y
  rcases le_total 0 (weight t x) with hw|hw
  · rw [abs_of_nonneg hw,ratio]
    linarith [(weight_range ht x).2]
  rw [abs_of_nonpos hw]
  have hh := mul_le_mul_of_nonneg_right (weight_range ht x).1 hi.le
  linarith only [hh,layer_bound hν t hy,ratio_pos hν ht x hy]

end Coupling

end
end LSV.Calibration.CIR
