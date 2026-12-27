/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.LogSparse

/-!
# Derivative bound for the sparse logarithmic approximation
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

variable {Ω : Type} {H : ℕ → Ω → ℝ} {z : Ω} {D : ℕ → ℝ}

/-- The first part controls the active scales in the correction. The second
bounds the time or price derivative of the individual averages. -/
def sparseData (k : ℕ) (l : ℝ) (H : ℕ → Ω → ℝ) (z : Ω) (Z a : ℝ) (D : ℕ → ℝ) :=
  (∀ i, active l H i z → radius i^2 ≤ radius i^(4*k)*Z^k) ∧
  ∀ i, radius i^(4*k+1) * (a*|D i|) ≤ Z^k

theorem sparse_gain (hk : 0 < k) (ha : 0 < a) (hc : 0 ≤ C)
    (hC : ∀ r > (0:ℝ), ∀ x, |deriv (correct r) x| ≤ C)
    (hl : 0 < l) (hz : 1 ≤ Z) (hd : sparseData k l H z Z a D) (n : ℕ) :
    a * |deriv (correct (threshold l n)) (H (n+1) z-H n z) * (D (n+1)-D n)| ≤
      radius n * (sparseCost k*C*Z^(2*k+2)) := by
  have hr := radius_pos n
  by_cases hw : active l H n z
  · have hh := (sparsity hk hr (radius_le n) hz (hd.1 n hw)).2
    have he := sparse_motion ha hz hd.2 n hh
    rw [abs_mul,mul_left_comm]
    exact (mul_le_mul (hC _ (threshold_pos hl _) _) he (by positivity) hc).trans_eq (by ring)
  rw [correct_deriv_zero (threshold_pos hl _) (lt_of_not_ge hw),zero_mul,abs_zero,mul_zero]
  have := sparse_cost_pos k
  positivity

theorem sparse_rate [TopologicalSpace Ω] {γ : ℝ → Ω}
    (ht : ContinuousAt γ x) (hk : 0 < k) (hl : 0 < l) (ha : 0 < a) (hz : 1 ≤ Z)
    (hc : 1 ≤ C) (hC : ∀ r > (0:ℝ), ∀ x, |deriv (correct r) x| ≤ C)
    (hr : Local l H (γ x)) (hd : sparseData k l H (γ x) Z a D)
    (hg : ∀ n, HasDerivAt (fun t => H n (γ t)) (D n) x) :
    a * |deriv (fun t => blend l H (γ t)) x| ≤ (1+2*sparseCost k*C)*Z^(2*k+2) := by
  obtain ⟨n,hn⟩ := local_sum hl hr
  let d := fun i => deriv (correct (threshold l i)) (H (i+1) (γ x)-H i (γ x)) * (D (i+1)-D i)
  have he : HasDerivAt (fun t => blend l H (γ t)) (D 0 + ∑ i ∈ Finset.range n, d i) x := by
    refine HasDerivAt.congr_of_eventuallyEq ((hg 0).fun_add ?_) (hn.comp_tendsto ht)
    apply HasDerivAt.fun_sum
    exact fun i _ => ((correct_smooth _).differentiable (by simp) _).hasDerivAt.comp x
      ((hg (i+1)).fun_sub (hg i))
  have h₁ : a*|D 0| ≤ Z^(2*k+2) := by
    refine le_trans ?_ (pow_le_pow_right₀ hz (by omega : k ≤ 2*k+2))
    simpa [radius] using hd.2 0
  have h₂ : a*|∑ i ∈ Finset.range n, d i| ≤ 2*(sparseCost k*C*Z^(2*k+2)) := by
    apply (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) ha.le).trans
    rw [Finset.mul_sum]
    have hc' := zero_le_one.trans hc
    have := sparse_cost_pos k
    exact (Finset.sum_le_sum (fun i _ => sparse_gain hk ha hc' hC hl hz hd i)).trans
      (by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right (radius_bound _) (by positivity))
  rw [he.deriv]
  apply (mul_le_mul_of_nonneg_left (abs_add_le _ _) ha.le).trans
  linarith only [h₁,h₂]

end LogApprox
end
end LSV.Calibration.CIR
