/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.ObservedOrbitJetIntertwining

/-! Linearity of finite jets of observed linear orbits. -/

open scoped ContDiff

set_option autoImplicit false

namespace DufetelleMath.Analysis

/-- Observing a linear combination of strong orbits gives the same linear
combination of their observed jets at every shared order. -/
theorem observed_iteratedDeriv_linearCombination {X Y Z : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (P : ℝ → X →L[ℝ] Y) (L : Y →L[ℝ] Z) (x y : X) (a b : ℝ) {n : ℕ}
    (hx : ContDiff ℝ n (fun t => P t x)) (hy : ContDiff ℝ n (fun t => P t y)) :
    L (iteratedDeriv n (fun t => P t (a • x+b • y)) 0) =
      a • L (iteratedDeriv n (fun t => P t x) 0)+b • L (iteratedDeriv n (fun t => P t y) 0) := by
  have he : (fun t => P t (a • x+b • y)) = (a • (fun t => P t x))+(b • (fun t => P t y)) := by
    funext t
    exact (map_add (P t) (a • x) (b • y)).trans
      (congrArg₂ (·+·) (map_smul (P t) a x) (map_smul (P t) b y))
  have hax : ContDiff ℝ n (a • fun t => P t x) := contDiff_const.smul hx
  have hby : ContDiff ℝ n (b • fun t => P t y) := contDiff_const.smul hy
  rw [he,iteratedDeriv_add hax.contDiffAt hby.contDiffAt,
    iteratedDeriv_const_smul_field,iteratedDeriv_const_smul_field,map_add,map_smul,map_smul]

end DufetelleMath.Analysis
