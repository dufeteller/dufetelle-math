/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Heston.CIR.LaplaceEvolution

/-! Backward logarithmic CIR affine coefficients and drift cancellation. -/

open Set

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace DufetelleMath.MathematicalFinance

open LSV.HestonPreparation

/-- The factor coefficient of the logarithmic CIR terminal Laplace test. -/
noncomputable def cirBackwardAffineLogSlope (κ ξ z T t : ℝ) : ℝ :=
  -cirD κ ξ z (T-t)

/-- The deterministic part of the logarithmic CIR terminal Laplace test. -/
noncomputable def cirBackwardAffineLogIntercept (κ ξ ν z T t : ℝ) : ℝ :=
  -ν*Real.log (cirQ κ ξ z (T-t))

/-- The affine exponential recovers the published CIR Laplace test. -/
theorem exp_cirBackwardAffineLog_eq_cirPhi (κ ξ ν z T t y : ℝ) :
    Real.exp (cirBackwardAffineLogIntercept κ ξ ν z T t+cirBackwardAffineLogSlope κ ξ z T t*y) =
      cirPhi κ ξ ν z (T-t) y := by
  unfold cirBackwardAffineLogIntercept cirBackwardAffineLogSlope cirPhi
  congr 1
  ring

/-- The backward coefficient carries the signed CIR Riccati rate. -/
theorem hasDerivAt_cirBackwardAffineLogSlope {κ ξ z T t : ℝ}
    (hκ : 0 < κ) (hz : 0 ≤ z) (ht : t ≤ T) :
    let c := cirBackwardAffineLogSlope κ ξ z T
    HasDerivAt c (κ*c t-ξ^2/2*(c t)^2) t := by
  intro c
  have hre : HasDerivAt (fun v : ℝ => T-v) (-1) t := (hasDerivAt_id t).const_sub T
  have h := ((cirD_derivative κ ξ z (T-t) hκ hz (sub_nonneg.mpr ht)).comp t hre).neg
  convert h using 1
  · rfl
  · dsimp only [c,cirBackwardAffineLogSlope]
    ring

/-- The backward log intercept has rate `-κ θ` times the backward slope. -/
theorem hasDerivAt_cirBackwardAffineLogIntercept {κ θ ξ ν z T t : ℝ}
    (hκ : 0 < κ) (hz : 0 ≤ z) (ht : t ≤ T) (hν : ν*ξ^2/2 = κ*θ) :
    HasDerivAt (cirBackwardAffineLogIntercept κ ξ ν z T)
      (-(κ*θ)*cirBackwardAffineLogSlope κ ξ z T t) t := by
  have hre : HasDerivAt (fun v : ℝ => T-v) (-1) t := (hasDerivAt_id t).const_sub T
  have hq := cirQ_positive κ ξ z (T-t) hκ hz (sub_nonneg.mpr ht)
  have h := ((((cirQ_derivative κ ξ z (T-t) hκ).log hq.ne').comp t hre).const_mul (-ν))
  convert h using 1
  · rfl
  · unfold cirBackwardAffineLogSlope cirD
    rw [← hν]
    ring

/-- For CIR drift and bracket density the logarithmic backward test has
exactly minus half its own bracket drift. -/
theorem cirBackwardAffineLog_drift_cancel {κ θ ξ ν z T t y : ℝ}
    (hκ : 0 < κ) (hz : 0 ≤ z) (ht : t ≤ T) (hν : ν*ξ^2/2 = κ*θ) :
    let A := cirBackwardAffineLogIntercept κ ξ ν z T
    let c := cirBackwardAffineLogSlope κ ξ z T
    deriv A t+deriv c t*y+c t*(κ*(θ-y)) = -(c t)^2*(ξ^2*y)/2 := by
  intro A c
  rw [(hasDerivAt_cirBackwardAffineLogIntercept hκ hz ht hν).deriv,
    (hasDerivAt_cirBackwardAffineLogSlope (ξ := ξ) hκ hz ht).deriv]
  ring

end DufetelleMath.MathematicalFinance
