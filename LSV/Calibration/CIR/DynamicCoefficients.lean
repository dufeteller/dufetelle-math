/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.DynamicAdjacent

/-!
# Localized coefficients of the homogeneous chain rule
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
open SmoothCut (θ C window)
variable (n : ℕ)

variable (i : ℕ) {j : ℕ}


def α (z : ℝ × ℝ) := Chain.first (Bin.f i) (U.ratio n z)
def γ (z : ℝ × ℝ) := Chain.second (Bin.f i) (U.ratio n z)
def curvature (z : ℝ × ℝ) := deriv (Bin.f i) (log (U.ratio n z)) +
  deriv (deriv (Bin.f i)) (log (U.ratio n z))

theorem off (hz : U.Values z) (he : ¬ U.band n i z) :
    U.α n i z = 0 ∧ U.γ n i z = 0 ∧ U.curvature n i z = 0 := by
  obtain ⟨hl,hm,hu⟩ := U.off_band n i hz he
  simp only [α,γ,curvature,Chain.first,Chain.second,hl,hm,hu,mul_zero,add_zero,and_self]

theorem fields_meas : Measurable (U.α n i) ∧ Measurable (U.γ n i) ∧ Measurable (U.curvature n i) := by
  have hh := (U.ratio_meas n).log
  have hd := (measurable_deriv (Bin.f i)).comp hh
  exact ⟨(((Bin.smooth i).continuous.measurable.comp hh).add hd),
    (U.ratio_meas n).neg.mul hd,hd.add ((measurable_deriv _).comp hh)⟩

theorem coefficient_size (hj : j = n ∨ j = n+1) (hz : U.Values z) :
    |U.α j i z| ≤ 2*(binCost P*Λ n) ∧
    |U.γ j i z| ≤ U.ratio j z * (binCost P*Λ n) ∧
    |U.curvature j i z| ≤ 2*(binCost P*Λ n) := by
  have he : binCost P * Λ n = 3*Bin.K*width P n := by unfold binCost width;ring
  obtain ⟨hf,hd,hdd⟩ := Bin.bounds i (width_one P n) (U.log_size n hj hz)
  have hp := (show (0:ℝ) ≤ 1/3 by norm_num).trans (U.ratio_bounds j hz).1
  rw [he,two_mul,γ,Chain.second,abs_mul,abs_neg,abs_of_nonneg hp]
  exact ⟨(abs_add_le ..).trans (add_le_add hf hd),mul_le_mul_of_nonneg_left hd hp,
    (abs_add_le ..).trans (add_le_add hd hdd)⟩

theorem coefficient_motion : ∀ᵐ z ∂U.law,
    |U.α (n+1) i z-U.α n i z| ≤ 2*(binCost P*Λ n)*(logCost P * U.ω n z) ∧
    |U.γ (n+1) i z-U.γ n i z| ≤
      (stepCost P+logCost P)*(binCost P*Λ n)*U.ω n z*U.ratio n z := by
  filter_upwards [U.movements n,U.paid_values] with z h hz
  have he : 3*Bin.K*width P n = binCost P * Λ n := by unfold binCost width;ring
  have hp := (show (0:ℝ) ≤ 1/3 by norm_num).trans (U.ratio_bounds n hz).1
  have hk := mul_nonneg (binCost_pos P).le (zero_le_one.trans (Λ_one n))
  have hl := Bin.lip i (width_one P n) (U.log_size n (.inl rfl) hz) (U.log_size n (.inr rfl) hz)
  have hd := (Bin.bounds i (width_one P n) (U.log_size n (.inr rfl) hz)).2.1
  rw [he] at hd hl
  have h₁ := hl.1.trans (mul_le_mul_of_nonneg_left h.2 hk)
  have h₂ := hl.2.trans (mul_le_mul_of_nonneg_left h.2 hk)
  constructor
  · rw [α,α,Chain.first,Chain.first,add_sub_add_comm,two_mul,add_mul]
    exact (abs_add_le ..).trans (add_le_add h₁ h₂)
  let a := U.ratio (n+1) z
  let b := U.ratio n z
  let X := deriv (Bin.f i) (log a)
  let Y := deriv (Bin.f i) (log b)
  change |(-a*X - -b*Y)| ≤ _
  rw [show -a*X - -b*Y = -((a-b)*X + b*(X-Y)) by ring,abs_neg]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg hp]
  exact (add_le_add (mul_le_mul h.1 hd (abs_nonneg _) (by
    have := zero_le_one.trans (step_one P)
    have := (U.ω_bounds n hz).1.1
    positivity)) (mul_le_mul_of_nonneg_left h₂ hp)).trans_eq (by ring)

end Quadratic.Construction
end
end LSV.Calibration.CIR
