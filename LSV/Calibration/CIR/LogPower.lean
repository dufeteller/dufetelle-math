/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.LogEnvelope

/-!
# From the high moment of spatial averages to the required exponent
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open scoped ContDiff
namespace LogApprox
open Flux (radius radius_pos radius_le radius_limit)
open CIR.Dynamic (Budget)
variable {x y l r a b P K C L Z : ℝ} {n N : ℕ}

variable {Ω : Type} {H : ℕ → Ω → ℝ} {z : Ω}

variable [MeasurableSpace Ω] {μ : Measure Ω} {D : ℕ → Ω → ℝ}


theorem power_bound (hP : 0 ≤ P) (hN : 4*P ≤ N)
    (hz : 1 ≤ Z) (hc : 0 ≤ C) (hx : |x|/L ≤ C*Z^4) (hL : 0 < L) :
    (|x|/L)^P ≤ C^P * Z^N := by
  have hp := zero_le_one.trans hz
  apply (Real.rpow_le_rpow (by positivity) hx hP).trans
  rw [Real.mul_rpow hc (by positivity),← Real.rpow_natCast_mul hp]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le hz (by simpa using hN)

theorem Moments.test (h : Moments μ N K D) (hk : 0 ≤ K) (hn : N ≠ 0)
    (hP : 0 ≤ P) (hN : 4*P ≤ N) (hc : 0 ≤ C) (hL : 0 < L)
    {f : Ω → ℝ} (hm : Measurable f)
    (hf : ∀ᵐ z ∂μ, |f z|/L ≤ C*envelope N D z^4) :
    Budget μ (fun z => (|f z|/L)^P) (C^P*(3*K)) := by
  have hh := (h.total_budget hk).scale (Real.rpow_nonneg hc P)
  have he := hh.dominate (g := fun z => (|f z|/L)^P)
    (by apply Measurable.aestronglyMeasurable; fun_prop) (by
      filter_upwards [h.finite,hf] with z hz ht
      obtain ⟨h1,h2,_⟩ := envelope_bound hn hz
      rw [abs_of_nonneg (Real.rpow_nonneg (by positivity : 0 ≤ |f z|/L) P),← h2]
      exact power_bound hP hN h1 hc ht hL)
  refine ⟨he.1,?_⟩
  exact (le_abs_self _).trans he.2

end LogApprox
end
end LSV.Calibration.CIR
