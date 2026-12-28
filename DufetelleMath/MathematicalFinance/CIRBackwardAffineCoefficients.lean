/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRBackwardAffineLog
import LSV.DeterministicTimeMultiplierExtension

/-! Continuous, uniformly bounded coefficients for the stopped CIR affine test. -/

open Set

set_option autoImplicit false
set_option maxHeartbeats 2300000

namespace DufetelleMath.MathematicalFinance

open LSV LSV.HestonPreparation

/-- The published backward CIR test has deterministic affine representatives
with a global C¹ slope and the exact bracket cancellation at every physical date. -/
theorem exists_cirBackwardAffineCoefficients {κ θ ξ ν z T : ℝ}
    (hκ : 0 < κ) (hz : 0 ≤ z) (hT : 0 ≤ T) (hν : ν*ξ^2/2 = κ*θ) :
    ∃ a a' c c' : ℝ → ℝ, ContinuousOn a (Icc 0 T) ∧ ContinuousOn a' (Icc 0 T) ∧
      Continuous c ∧ Continuous c' ∧ (∀ t ∈ Icc 0 T, HasDerivAt a (a' t) t) ∧
      (∀ t, HasDerivAt c (c' t) t) ∧
      (∀ t ∈ Icc 0 T, ∀ y, Real.exp (a t+c t*y) = cirPhi κ ξ ν z (T-t) y) ∧
      (∀ t ∈ Icc 0 T, ∀ y ≥ 0, a' t+c' t*y+c t*(κ*(θ-y)) = -(c t*(ξ*Real.sqrt y))^2/2) := by
  let a := cirBackwardAffineLogIntercept κ ξ ν z T
  let c₀ := cirBackwardAffineLogSlope κ ξ z T
  let a' (t : ℝ) := -(κ*θ)*c₀ t
  let c₀' (t : ℝ) := κ*c₀ t-ξ^2/2*(c₀ t)^2
  have ha (t : ℝ) (ht : t ∈ Icc 0 T) : HasDerivAt a (a' t) t :=
    hasDerivAt_cirBackwardAffineLogIntercept hκ hz ht.2 hν
  have hc (t : ℝ) (ht : t ∈ Icc 0 T) : HasDerivAt c₀ (c₀' t) t :=
    hasDerivAt_cirBackwardAffineLogSlope hκ hz ht.2
  have haC : ContinuousOn a (Icc 0 T) := fun t ht => (ha t ht).continuousAt.continuousWithinAt
  have hcC : ContinuousOn c₀ (Icc 0 T) := fun t ht => (hc t ht).continuousAt.continuousWithinAt
  have ha'C : ContinuousOn a' (Icc 0 T) := continuousOn_const.mul hcC
  have hc'C : ContinuousOn c₀' (Icc 0 T) := (continuousOn_const.mul hcC).sub
    (continuousOn_const.mul (hcC.pow 2))
  obtain ⟨c,c',hC,hC',hCD,he,he'⟩ := exists_timeMultiplierExtension hT c₀ c₀' hc'C hc
  refine ⟨a,a',c,c',haC,ha'C,hC,hC',ha,hCD,?_,?_⟩
  · intro t ht y
    rw [he ht]
    exact exp_cirBackwardAffineLog_eq_cirPhi κ ξ ν z T t y
  · intro t ht y hy
    have h := cirBackwardAffineLog_drift_cancel (t := t) (y := y) hκ hz ht.2 hν
    change deriv a t+deriv c₀ t*y+c₀ t*(κ*(θ-y)) = -(c₀ t)^2*(ξ^2*y)/2 at h
    rw [(ha t ht).deriv,(hc t ht).deriv] at h
    simpa only [he ht,he' ht,mul_pow,Real.sq_sqrt hy,mul_assoc,neg_mul] using h

end DufetelleMath.MathematicalFinance
