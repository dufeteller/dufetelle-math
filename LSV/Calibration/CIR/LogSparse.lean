/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.LogFamily

/-!
# Sampling logarithmic averages at every kth level for the time weight in (55)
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

variable {Ω : Type} {H : ℕ → Ω → ℝ} {z : Ω}

def sparse (k : ℕ) (H : ℕ → Ω → ℝ) (n : ℕ) := H (k*n)

theorem sparse_scale (k n : ℕ) (l : ℝ) :
    scale l (k*n) = l*radius n^(4*k) := by
  unfold scale radius
  rw [mul_comm k n,pow_mul,← pow_mul,← pow_mul,mul_comm 4 k,pow_mul]

/-- At every active increment the power of the relative scale pays for
one full power of the control and two additional kth roots. -/
theorem sparsity (hk : 0 < k) (hr : 0 < r) (hr' : r ≤ 1) (hz : 1 ≤ Z)
    (ha : r^2 ≤ r^(4*k)*Z^k) :
    1 ≤ r^2*Z ∧ 1 ≤ r^(4*k+2)*Z^(k+2) := by
  have hp := zero_le_one.trans hz
  have h₀ : 1 ≤ (r^2*Z)^k := by
    apply le_of_mul_le_mul_left _ (pow_pos hr 2)
    rw [mul_one,mul_pow,← pow_mul,← mul_assoc,← pow_add]
    exact ha.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one hr.le hr' (by omega)) (by positivity))
  have h : 1 ≤ r^2*Z := by
    apply le_of_pow_le_pow_left₀ hk.ne' (by positivity)
    rwa [one_pow]
  refine ⟨h,?_⟩
  apply le_of_mul_le_mul_left _ (pow_pos hr 2)
  rw [mul_one]
  have hh := mul_le_mul ha (one_le_pow₀ h (n := 2)) zero_le_one (by positivity)
  rw [mul_one] at hh
  refine hh.trans_eq ?_
  rw [pow_add,pow_add]
  ring

def sparseCost (k : ℕ) : ℝ := 2^(4*k+1)+1

theorem sparse_cost_pos (k : ℕ) : 0 < sparseCost k := by unfold sparseCost; positivity

theorem sparse_motion {D : ℕ → ℝ} (ha : 0 < a) (hz : 1 ≤ Z)
    (hd : ∀ i, radius i^(4*k+1) * (a*|D i|) ≤ Z^k) (n : ℕ)
    (hh : 1 ≤ radius n^(4*k+2)*Z^(k+2)) :
    a*|D (n+1)-D n| ≤ radius n*(sparseCost k*Z^(2*k+2)) := by
  let j := 4*k+1
  have hr := radius_pos n
  have hp := zero_le_one.trans hz
  have hnext : radius n^j * (a*|D (n+1)|) ≤ 2^j * Z^k := by
    have hu := hd (n+1)
    rw [radius_next,div_pow,div_mul_eq_mul_div,div_le_iff₀ (by positivity),mul_comm (Z^k)] at hu
    exact hu
  have hu : radius n^j * (a*|D (n+1)-D n|) ≤ sparseCost k * Z^k := by
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (abs_sub _ _) ha.le) (pow_nonneg hr.le j)).trans ?_
    rw [mul_add,mul_add,sparseCost,add_mul,one_mul]
    exact add_le_add hnext (hd n)
  have he := mul_le_mul_of_nonneg_left hu (show 0 ≤ radius n*Z^(k+2) by positivity)
  have hg := mul_le_mul_of_nonneg_right hh (show 0 ≤ a*|D (n+1)-D n| by positivity)
  rw [one_mul] at hg
  refine hg.trans ((le_of_eq ?_).trans (he.trans_eq ?_))
  · rw [show 4*k+2 = j+1 by rfl,pow_succ]
    ring
  rw [show 2*k+2 = k+(k+2) by omega,pow_add]
  ring

end LogApprox
end
end LSV.Calibration.CIR
