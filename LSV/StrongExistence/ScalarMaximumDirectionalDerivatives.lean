/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.ScalarMaximumApproximation
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! Directional derivatives for the expected Itô identity of a smooth
test of the maximum of a scalar pair. -/

open scoped ContDiff
set_option autoImplicit false

namespace LSV

/-- Differentiation along a line in the pair of positions uses the
first-derivative weight of the smoothed maximum. -/
theorem smoothScalarMaximum_hasDerivAt_line (ε x y u v s : ℝ) (hε : 0 < ε) :
    HasDerivAt (fun r => smoothScalarMaximum ε (x+r*u) (y+r*v))
      (smoothScalarMaximumWeight ε (x+s*u) (y+s*v)*u +
        (1-smoothScalarMaximumWeight ε (x+s*u) (y+s*v))*v) s := by
  have hx := (hasDerivAt_const s x).add ((hasDerivAt_id s).mul_const u)
  have hy := (hasDerivAt_const s y).add ((hasDerivAt_id s).mul_const v)
  have hz := (smoothAbsolute_hasDerivAt ε (x+s*u-(y+s*v)) hε).comp s (hx.sub hy)
  have h := ((hx.add hy).add hz).div_const 2
  have hh : HasDerivAt (fun r => smoothScalarMaximum ε (x+r*u) (y+r*v))
      ((u+v+deriv (smoothAbsolute ε) (x+s*u-(y+s*v))*(u-v))/2) s := by
    rw [(smoothAbsolute_hasDerivAt ε (x+s*u-(y+s*v)) hε).deriv]
    simpa only [smoothScalarMaximum,Pi.add_apply,Pi.sub_apply,Function.comp_apply,
      zero_add,one_mul,id_eq] using h
  convert hh using 1
  unfold smoothScalarMaximumWeight
  ring

/-- The derivative of the first-coordinate weight along the same line. -/
theorem smoothScalarMaximumWeight_hasDerivAt_line (ε x y u v s : ℝ) (hε : 0 < ε) :
    HasDerivAt (fun r => smoothScalarMaximumWeight ε (x+r*u) (y+r*v))
      (deriv (deriv (smoothAbsolute ε)) (x+s*u-(y+s*v))*(u-v)/2) s := by
  have hx := (hasDerivAt_const s x).add ((hasDerivAt_id s).mul_const u)
  have hy := (hasDerivAt_const s y).add ((hasDerivAt_id s).mul_const v)
  have hd : Differentiable ℝ (deriv (smoothAbsolute ε)) :=
    (ContDiff.deriv' (n := 1) (smoothAbsolute_contDiff ε hε)).differentiable (by simp)
  have hz := (hd _).hasDerivAt.comp s (hx.sub hy)
  have hh := ((hasDerivAt_const s (1 : ℝ)).add hz).div_const 2
  simpa only [smoothScalarMaximumWeight,Pi.add_apply,Pi.sub_apply,Function.comp_apply,
    zero_add,one_mul,id_eq] using hh

/-- The first directional derivative of a test of the smoothed maximum
multiplies the drift blend by the scalar derivative of the test. -/
theorem smoothScalarMaximum_test_directional_first
    (ε x y u v : ℝ) (hε : 0 < ε) (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) :
    let M := smoothScalarMaximum ε x y
    let W := smoothScalarMaximumWeight ε x y
    deriv (fun s => φ (smoothScalarMaximum ε (x+s*u) (y+s*v))) 0 =
      deriv φ M*(W*u+(1-W)*v) := by
  intro M W
  have h := (hφ.differentiable (by simp) _).hasDerivAt.comp (0 : ℝ)
    (smoothScalarMaximum_hasDerivAt_line ε x y u v 0 hε)
  simpa only [M,W,zero_mul,add_zero,Function.comp_def] using h.deriv

/-- For the common Brownian input, the diffusion direction is the pair
of scalar amplitudes. Half the second directional derivative is the
diffusion part of the smooth-maximum generator. -/
theorem smoothScalarMaximum_test_directional_second
    (ε x y u v : ℝ) (hε : 0 < ε) (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) :
    let M := smoothScalarMaximum ε x y
    let W := smoothScalarMaximumWeight ε x y
    deriv (deriv (fun s => φ (smoothScalarMaximum ε (x+s*u) (y+s*v)))) 0 / 2 =
      deriv φ M*deriv (deriv (smoothAbsolute ε)) (x-y)*(u-v)^2/4 +
      deriv (deriv φ) M*(W*u+(1-W)*v)^2/2 := by
  intro M W
  let m := fun s => smoothScalarMaximum ε (x+s*u) (y+s*v)
  let w := fun s => smoothScalarMaximumWeight ε (x+s*u) (y+s*v)
  let d := fun s => w s*u+(1-w s)*v
  have hi (s : ℝ) : HasDerivAt m (d s) s :=
    smoothScalarMaximum_hasDerivAt_line ε x y u v s hε
  have he : deriv (fun s => φ (m s)) = fun s => deriv φ (m s)*d s := by
    funext s
    exact ((hφ.differentiable (by simp) _).hasDerivAt.comp s (hi s)).deriv
  have hwi := smoothScalarMaximumWeight_hasDerivAt_line ε x y u v 0 hε
  change HasDerivAt w _ 0 at hwi
  have hdi := (hwi.mul_const u).add (((hasDerivAt_const 0 (1 : ℝ)).sub hwi).mul_const v)
  have hφ₂ : ContDiff ℝ 2 φ := hφ.of_le (by simp)
  have hdφ : Differentiable ℝ (deriv φ) :=
    (ContDiff.deriv' (n := 1) hφ₂).differentiable (by simp)
  rw [show (fun s => φ (smoothScalarMaximum ε (x+s*u) (y+s*v))) = fun s => φ (m s) from rfl,he]
  have h := ((hdφ _).hasDerivAt.comp 0 (hi 0)).mul hdi
  have hh : HasDerivAt (fun s => deriv φ (m s)*d s) _ 0 := h
  rw [hh.deriv]
  simp only [m,w,d,M,W,Pi.add_apply,Pi.sub_apply,Function.comp_apply,zero_mul,add_zero]
  ring

end LSV
