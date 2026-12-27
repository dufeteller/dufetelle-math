/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.LogSparseDerivatives

/-!
# The integrated bound for sparse logarithmic corrections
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
variable {x y l r a b P K C L Z : ℝ} {n N k : ℕ}

variable {Ω : Type} {z : Ω} {D : ℕ → Ω → ℝ}

def root (k N : ℕ) (D : ℕ → Ω → ℝ) (z : Ω) :=
  envelope N D z ^ ((k:ℝ)⁻¹)

theorem root_bound (hk : 0 < k) (hn : N ≠ 0) (hd : ∃ M, ∀ n, D n z ∈ Icc 0 M) :
    1 ≤ root k N D z ∧ root k N D z^(k*N) = total N D z ∧
    ∀ n, radius n*D n z ≤ root k N D z^k := by
  obtain ⟨hl,he,hb⟩ := envelope_bound hn hd
  have hh : root k N D z^k = envelope N D z :=
    Real.rpow_inv_natCast_pow (zero_le_one.trans hl) hk.ne'
  rw [pow_mul,hh]
  exact ⟨one_le_rpow hl (by positivity),he,hb⟩

theorem sparse_power (hP : 0 ≤ P) (hN : ((2*k+2:ℕ):ℝ)*P ≤ ((k*N:ℕ):ℝ))
    (hz : 1 ≤ Z) (hc : 0 ≤ C) (hx : |x|/L ≤ C*Z^(2*k+2)) (hL : 0 < L) :
    (|x|/L)^P ≤ C^P * Z^(k*N) := by
  have hp := zero_le_one.trans hz
  apply (Real.rpow_le_rpow (by positivity) hx hP).trans
  rw [Real.mul_rpow hc (by positivity),← Real.rpow_natCast_mul hp]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le hz hN

variable [MeasurableSpace Ω] {μ : Measure Ω}

theorem Moments.sparse_test (h : Moments μ N K D) (hk : 0 < k) (hK : 0 ≤ K) (hn : N ≠ 0)
    (hP : 0 ≤ P) (hN : ((2*k+2:ℕ):ℝ)*P ≤ ((k*N:ℕ):ℝ)) (hc : 0 ≤ C) (hL : 0 < L)
    {f : Ω → ℝ} (hm : Measurable f)
    (hf : ∀ᵐ z ∂μ, |f z|/L ≤ C*root k N D z^(2*k+2)) :
    Budget μ (fun z => (|f z|/L)^P) (C^P*(3*K)) := by
  have hh := (h.total_budget hK).scale (Real.rpow_nonneg hc P)
  have he := hh.dominate (g := fun z => (|f z|/L)^P)
    (by apply Measurable.aestronglyMeasurable; fun_prop) (by
      filter_upwards [h.finite,hf] with z hz ht
      obtain ⟨h1,h2,_⟩ := root_bound hk hn hz
      rw [abs_of_nonneg (Real.rpow_nonneg (by positivity : 0 ≤ |f z|/L) P),← h2]
      exact sparse_power hP hN h1 hc ht hL)
  exact ⟨he.1,(le_abs_self _).trans he.2⟩

end LogApprox
end
end LSV.Calibration.CIR
