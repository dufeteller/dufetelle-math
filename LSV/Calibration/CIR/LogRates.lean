/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.LogBlend

/-!
# Dyadic gain for the price and time derivatives of a locally finite blend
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


def controlled (l : ℝ) (H : ℕ → Ω → ℝ) (z : Ω) (Z a : ℝ) (D : ℕ → ℝ) :=
  rare l H z Z ∧ ∀ n : ℕ, radius n^5 * (a*|D n|) ≤ Z

variable {D : ℕ → ℝ}

theorem gain (ha : 0 < a) (hc : 0 ≤ C) (hC : ∀ r > (0:ℝ), ∀ x, |deriv (correct r) x| ≤ C)
    (hl : 0 < l) (hd : controlled l H z Z a D) (n : ℕ) :
    a * |deriv (correct (threshold l n)) (H (n+1) z-H n z) * (D (n+1)-D n)| ≤
      radius n * (33*C*Z^4) := by
  have hr := radius_pos n
  by_cases hw : active l H n z
  · have hp := hd.1 n hw
    have hu : radius n^5 * (a*|D (n+1)-D n|) ≤ 33*Z := by
      have hh := hd.2 (n+1)
      rw [radius_next] at hh
      apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (abs_sub _ _) ha.le) (pow_nonneg hr.le 5)).trans
      linarith only [hh,hd.2 n]
    have he : a*|D (n+1)-D n| ≤ radius n*(33*Z^4) := by
      have hu' := le_self_pow₀ hp (by decide : (3:ℕ) ≠ 0)
      have hh : 1 ≤ (radius n^2*Z)^3 := hp.trans hu'
      have hZ := le_trans (show 0 ≤ radius n^5 * (a*|D n|) by positivity) (hd.2 n)
      have h₁ := mul_le_mul_of_nonneg_left hu (show 0 ≤ radius n*Z^3 by positivity)
      have h₂ := mul_le_mul_of_nonneg_right hh
        (show 0 ≤ a*|D (n+1)-D n| by positivity)
      linarith only [h₁,h₂]
    rw [abs_mul,mul_left_comm]
    exact (mul_le_mul (hC _ (threshold_pos hl _) _) he (by positivity) hc).trans_eq (by ring)
  rw [correct_deriv_zero (threshold_pos hl _) (lt_of_not_ge hw),zero_mul,abs_zero,mul_zero]
  positivity

theorem rate [TopologicalSpace Ω] {γ : ℝ → Ω}
    (ht : ContinuousAt γ x) (hl : 0 < l) (ha : 0 < a) (hz : 1 ≤ Z)
    (hc : 1 ≤ C) (hC : ∀ r > (0:ℝ), ∀ x, |deriv (correct r) x| ≤ C)
    (hr : Local l H (γ x)) (hd : controlled l H (γ x) Z a D)
    (hg : ∀ n, HasDerivAt (fun t => H n (γ t)) (D n) x) :
    a * |deriv (fun t => blend l H (γ t)) x| ≤ (1+66*C)*Z^4 := by
  obtain ⟨n,hn⟩ := local_sum hl hr
  let d := fun i => deriv (correct (threshold l i)) (H (i+1) (γ x)-H i (γ x)) * (D (i+1)-D i)
  have he : HasDerivAt (fun t => blend l H (γ t)) (D 0 + ∑ i ∈ Finset.range n, d i) x := by
    refine HasDerivAt.congr_of_eventuallyEq ((hg 0).fun_add ?_) (hn.comp_tendsto ht)
    apply HasDerivAt.fun_sum
    exact fun i _ => ((correct_smooth _).differentiable (by simp) _).hasDerivAt.comp x
      ((hg (i+1)).fun_sub (hg i))
  have h₁ : a*|D 0| ≤ Z^4 := by
    apply le_trans _ (le_self_pow₀ hz (by decide : (4:ℕ) ≠ 0))
    simpa [radius] using hd.2 0
  have h₂ : a*|∑ i ∈ Finset.range n, d i| ≤ 2*(33*C*Z^4) := by
    apply (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) ha.le).trans
    rw [Finset.mul_sum]
    have hc' := zero_le_one.trans hc
    exact (Finset.sum_le_sum (fun i _ => gain ha hc' hC hl hd i)).trans
      (by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right (radius_bound _) (by positivity))
  rw [he.deriv]
  apply (mul_le_mul_of_nonneg_left (abs_add_le _ _) ha.le).trans
  linarith only [h₁,h₂]

end LogApprox
end
end LSV.Calibration.CIR
