/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Heston.CIR.LaplaceSplitBounds

/-! Uniform Laplace integral estimate for inverse moments of the CIR factor. -/

open MeasureTheory Set

set_option autoImplicit false

namespace LSV.Heston

/-- The Laplace integral is finite for every `0 < p < ν`. The bound is
independent of the positive scale `c`. -/
theorem cir_laplace_integral_bound (c d ν p : ℝ) (hc : 0 < c) (hd : 0 < d)
    (hp : 0 < p) (hpν : p < ν) :
    IntegrableOn (fun s : ℝ => s ^ (p - 1) * HestonPreparation.laplaceKernel c d ν s)
      (Ioi 0) ∧
    (∫ s in Ioi 0, s ^ (p - 1) * HestonPreparation.laplaceKernel c d ν s) ≤
      (2 / d) ^ p * (Real.Gamma p + p ^ p * Real.exp (-p) / (ν - p)) :=
  HestonPreparation.laplace_integral_uniform_bound c d ν p hc hd hp hpν

end LSV.Heston
