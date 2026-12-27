/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.CouplingSlope
import LSV.Calibration.CIR.CouplingLaw

/-!
# Classical derivatives of the two physical roots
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


def H (ν t x y : ℝ) :=
  change t x*(layer ν t y-width t)/(ratio ν t x y*norm t x)
def g (ν t x y : ℝ) :=
  -1 - weight t x*( (width t)⁻¹-1)*layer ν t y/ratio ν t x y

theorem root_derivative {f : ℝ → ℝ} (hd : HasDerivAt f (f x * a) x) (hp : 0 < f x) :
    HasDerivAt (fun z => √(f z)) (√(f x)*a/2) x := by
  convert hd.sqrt hp.ne' using 1
  have hh := sqrt_pos.mpr hp
  field_simp
  rw [sq_sqrt hp.le,mul_comm]

theorem layer_deriv (ν t y : ℝ) : HasDerivAt (layer ν t)
    (-((width t)⁻¹-1)*layer ν t y) y := by
  have hh := (((hasDerivAt_id' y).const_mul ((width t)⁻¹-1)).neg.exp).div_const (width t^ν)
  convert hh using 1 <;> try rfl
  simp only [layer,relative,Layer.shrink,Pi.neg_apply]
  ring

theorem relative_eq (ν t x : ℝ) (hy : 0 < y) : Layer.relative ν (U ν (t,x)) y =
    exp (-y)/Gamma ν * ratio ν t x y := by
  simp only [Layer.relative,U,Layer.gamma]
  rw [← mul_assoc,← mul_div_assoc,← mul_assoc,← rpow_add hy,show 1-ν+(ν-1)=0 by ring,
    rpow_zero,one_mul]

include hν ht

theorem ratio_strict (x : ℝ) (hy : 0 < y) : 0 < ratio ν t x y :=
  lt_of_lt_of_le (by norm_num) (ratio_pos hν ht x hy)

theorem horizontal (x : ℝ) (hy : 0 < y) :
    HasDerivAt (fun z => Wave.hRoot (U ν) (t,z) y)
      (Wave.hRoot (U ν) (t,x) y*H ν t x y/2) x := by
  have hp := hν.1
  have hn : 0 < norm t x := lt_of_lt_of_le (by norm_num) (norm_range ht x).1
  have hr := ratio_strict hν ht x hy
  have hw := weight_deriv t x
  have hm := (((hw.const_sub 1).add (hw.mul_const (width t))).const_mul ν)
  have he := ((hw.const_sub 1).add (hw.mul_const (layer ν t y))).const_mul (gamma ν y)
  have hd := (he.const_mul y).div hm (show M ν t x ≠ 0 from (mul_pos hp hn).ne')
  simp only [Wave.hRoot,(conditional_mean hν _ _).2]
  refine root_derivative ?_ (div_pos (mul_pos hy (U_pos hν ht x hy)) (mul_pos hp hn))
  convert hd using 1
  · rfl
  simp only [U,H,M]
  change _ = (y*(gamma ν y*(-change t x+change t x*layer ν t y))*(ν*norm t x) -
    y*(gamma ν y*ratio ν t x y)*(ν*(-change t x+change t x*width t)))/(ν*norm t x)^2
  field_simp
  unfold norm ratio
  ring

theorem vertical (x : ℝ) (hy : 0 < y) :
    HasDerivAt (Wave.vRoot ν (U ν) (t,x))
      (Wave.vRoot ν (U ν) (t,x) y*g ν t x y/2) y := by
  have hr := ratio_strict hν ht x hy
  have hh := ((layer_deriv ν t y).const_mul (weight t x)).const_add (1-weight t x)
  have he := ((hasDerivAt_id' y).neg.exp.div_const (Gamma ν)).mul hh
  have hd := he.congr_of_eventuallyEq (f₁ := Layer.relative ν (U ν (t,x)))
    ((lt_mem_nhds hy).mono fun _ hz => relative_eq _ _ _ hz)
  unfold Wave.vRoot
  refine root_derivative ?_ (mul_pos (rpow_pos_of_pos hy _) (U_pos hν ht x hy))
  convert hd using 1
  rw [relative_eq _ _ _ hy,g]
  simp only [Pi.neg_apply]
  change _ = exp (-y)*(-1)/Gamma ν * ratio ν t x y +
    exp (-y)/Gamma ν * (weight t x*(-((width t)⁻¹-1)*layer ν t y))
  have := Gamma_pos_of_pos hν.1
  field_simp
  ring

end Coupling

end
end LSV.Calibration.CIR
