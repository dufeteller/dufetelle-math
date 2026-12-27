/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.LocalisedFlux

/-!
# Spatial calculus for the coefficients of the homogeneous differential
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open Flux (radius radius_pos radius_le radius_limit)
namespace Truncated
variable {ν b r t x y α d p : ℝ} {k : ℕ}


open scoped ContDiff

theorem clip_twice (x : ℝ) : |deriv (deriv clip) x| ≤ Bin.K :=
  (Bin.shape_uniform true x).2.2

theorem clip_above (hx : log 2 < x) : deriv (deriv clip) x = 0 := by
  have he : clip =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [lt_mem_nhds hx] with y hy
    exact Bin.right _ hy.le
  exact (Bin.constant_derivatives he).2

namespace Test
variable (f g : Test) {T : ℝ}

def plus : Test := ⟨fun z => f.value z + g.value z,fun z => f.dx z + g.dx z,
  f.measurable.add g.measurable,f.slope.add g.slope⟩

def timesExp (c : ℝ) := (constant c).mul (f.apply Real.exp Real.contDiff_exp)

def clipSlope := f.apply (deriv clip) clip_smooth.deriv'

theorem timesExp_value (c : ℝ) (z : ℝ × ℝ) :
    (f.timesExp c).value z = c * exp (f.value z) := rfl

theorem timesExp_dx (c : ℝ) (z : ℝ × ℝ) :
    (f.timesExp c).dx z = (f.timesExp c).value z * f.dx z := by
  simp only [timesExp,mul,constant,apply,Real.deriv_exp,zero_mul,zero_add,mul_assoc]

variable {f g}
theorem Good.plus (hf : f.Good T) (hg : g.Good T) : (f.plus g).Good T :=
  by simpa only [Good,Test.plus,Test.sub,constant,zero_sub,sub_neg_eq_add] using
    hf.sub ((good_const 0).sub hg)

theorem Good.timesExp (hf : f.Good T) (c : ℝ) : (f.timesExp c).Good T :=
  (good_const c).mul (hf.apply Real.contDiff_exp)

theorem Good.clipSlope (hf : f.Good T) : f.clipSlope.Good T :=
  hf.apply clip_smooth.deriv'

end Test

end Truncated
end
end LSV.Calibration.CIR
