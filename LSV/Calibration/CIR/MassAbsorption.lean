/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.MassRecovery
import LSV.Calibration.CIR.Quotient

/-!
# Sublinear absorption of the signed pairing in (77)
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5.Parabolic (Field)
open CIR.Dynamic (Budget)
open Sequence.Limit (WeakSolution)
open LSV.Interval (Cylinder Model)
namespace Quadratic.Construction
variable {D : Market} {P : Parameters} {μ : ProbabilityMeasure (ℝ × ℝ)} {m : ℕ}
  (U : Construction D P μ m) {z : ℝ × ℝ} {K p : ℝ}

open LSV.Interval (SectionDerivative)
open Sequence.Limit (expense)

open Flux (radius radius_pos radius_le radius_limit)
variable {b H B : ℝ} {k : ℝ≥0}

open Truncated (Orders)
variable (R : Orders P.ν b) {j : ℕ}

variable (n i : ℕ)

open Truncated (clip clip_smooth)

open Truncated (surplus)

open SmoothCut (C)


open Truncated (Mild depth sourcePower)
variable {u T l γ δ J c : ℝ}


def signedCost (R : Orders P.ν b) (u T : ℝ) (m : ℕ) (B H J γ δ c N : ℝ) :=
  √(expense58 P.ν b B H)/2*N^(1/2+1/(2*b)) +
    (dropCost R B H*N^((1+R.exponent)/2)+fiveTerms R u T m B H J γ δ c N)

theorem power_small {p ε : ℝ} (K : ℝ) (hp : p < 1) (hε : 0 < ε) :
    ∃ C : ℝ, ∀ N ≥ (1:ℝ), K*N^p ≤ ε*N+C := by
  obtain ⟨C,_,h⟩ := sublinear (show 0 < max p (1/2) by positivity)
    (max_lt hp (by norm_num)) (by positivity : 0 < |K|+1) hε
  refine ⟨C,fun N hN => ?_⟩
  have hn := zero_lt_one.trans_le hN
  refine (mul_le_mul ((le_abs_self K).trans (le_add_of_nonneg_right one_pos.le))
    (rpow_le_rpow_of_exponent_le hN (le_max_left p (1/2)))
    (by positivity) (by positivity)).trans ?_
  linarith only [h N hN,hε]

theorem small_prefactor (K : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ c ∈ Ioc (0:ℝ) 1, K*c ≤ ε := by
  let c := min 1 (ε/(|K|+1))
  have hc : 0 < c := lt_min one_pos (by positivity)
  refine ⟨c,⟨hc,min_le_left ..⟩,?_⟩
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left ((le_abs_self K).trans (le_add_of_nonneg_right one_pos.le))
    hc.le).trans ((le_div_iff₀ (by positivity : 0 < |K|+1)).mp (min_le_right ..))

/-- The factor c is chosen from the source sum alone. The negative power of c
enters only the coefficient of the square root. -/
theorem signedCost_small (R : Orders P.ν b) (u T : ℝ) (m : ℕ) (B H J γ δ : ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ c ∈ Ioc (0:ℝ) 1, ∃ C : ℝ, ∀ N ≥ (1:ℝ),
      signedCost R u T m B H J γ δ c N ≤ ε*N+C := by
  have he : 0 < ε/5 := by positivity
  obtain ⟨c,hc,h⟩ := small_prefactor (∑' z, sourceWeight R u T m B H γ z) he
  have hp : (1:ℝ)/2+1/(2*b) < 1 := by
    have := (div_lt_iff₀ (mul_pos two_pos R.b_pos)).mpr (by linarith [R.high] :
      (1:ℝ) < 1/2*(2*b))
    linarith
  obtain ⟨C₁,h₁⟩ := power_small (√(expense58 P.ν b B H)/2) hp he
  obtain ⟨C₂,h₂⟩ := power_small (dropCost R B H) (by linarith [R.exponent_lt] :
    (1+R.exponent)/2 < 1) he
  obtain ⟨C₃,h₃⟩ := power_small (∑' z, rootWeight R u T m B H J γ δ c z)
    (by norm_num : (1:ℝ)/2 < 1) he
  obtain ⟨C₄,h₄⟩ := power_small (∑' z, dualWeight R u T m B H J z) (Gain.dual_range R.large).2 he
  refine ⟨c,hc,C₁+C₂+C₃+C₄+(∑' z, endsWeight P T m γ z)*c,fun N hN => ?_⟩
  unfold signedCost fiveTerms
  rw [Real.sqrt_eq_rpow N]
  linarith only [h₁ N hN,h₂ N hN,h₃ N hN,h₄ N hN,
    mul_le_mul_of_nonneg_right h (zero_le_one.trans hN)]

end Quadratic.Construction
end
end LSV.Calibration.CIR
