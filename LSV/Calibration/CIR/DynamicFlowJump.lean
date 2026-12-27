/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.DynamicCoefficients

/-!
# The localized flux estimate (10.12) for the normalized currents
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


def localizedFlow (z : ℝ × ℝ) := U.α n i z*U.flow n z + U.γ n i z*U.flow 0 z
def flowDelta (z : ℝ × ℝ) := U.localizedFlow (n+1) i z - U.localizedFlow n i z

def currentCost (P : Parameters) (u : ℝ) :=
  2*binCost P*logCost P*(1+fee P u) + 4*binCost P*fee P u +
    (stepCost P+logCost P)*binCost P*stepCost P*(1+fee P u)

theorem flowDelta_meas : Measurable (U.flowDelta n i) := by
  have hh (j : ℕ) : Measurable (U.localizedFlow j i) :=
    (((U.fields_meas j i).1.mul (U.flow_meas _)).add
      ((U.fields_meas j i).2.1.mul (U.flow_meas _)))
  exact (hh _).sub (hh _)

theorem flow_region (hz : U.Values z) (he : U.flowDelta n i z ≠ 0) : U.region n i z := by
  by_contra hv
  obtain ⟨ha,hb⟩ := not_or.mp hv
  obtain ⟨h₁,h₂,_⟩ := U.off n i hz ha
  obtain ⟨h₃,h₄,_⟩ := U.off (n+1) i hz hb
  exact he (by simp [flowDelta,localizedFlow,h₁,h₂,h₃,h₄])

theorem flow_move : ∀ᵐ z ∂U.law,
    |U.flow (n+1) z-U.flow n z| ≤ 2*fee P D.H.hi*U.ω n z*U.scale z := by
  filter_upwards [U.flow_error n,U.flow_error (n+1),U.paid_values] with z h h' hz
  have hk := fee_pos P D.H.hi
  have hu := zero_le_one.trans (U.scale_bounds z).1
  have hh := h'.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (U.ω_decreases n hz.fibre) hk.le) hu)
  rw [← sub_sub_sub_cancel_right (U.flow (n+1) z) (U.flow n z) (U.J z/2)]
  exact (abs_sub _ _).trans ((add_le_add hh h).trans_eq (by ring))

theorem flowDelta_bound : ∀ᵐ z ∂U.law,
    |U.flowDelta n i z| ≤ currentCost P D.H.hi * Λ n * (radius i)⁻¹ * |U.scale z| * U.ω n z := by
  filter_upwards [U.paid_values,U.coefficient_motion n i,U.flow_move n,U.flow_scale n,U.flow_scale 0]
    with z hz ht hv hf hg
  have hK := binCost_pos P
  have hL := zero_lt_one.trans_le (Λ_one n)
  have hc := zero_lt_one.trans_le (step_one P)
  have hl := logCost_pos P
  have hk := fee_pos P D.H.hi
  have hw := (U.ω_bounds n hz).1.1
  have hu := zero_lt_one.trans_le (U.scale_bounds z).1
  have hb : 1 ≤ (radius i)⁻¹ := one_le_inv₀ (radius_pos i) |>.mpr (radius_le i)
  have hp := zero_lt_one.trans_le hb
  have hC : 0 < currentCost P D.H.hi := by unfold currentCost;positivity
  rw [abs_of_pos hu]
  by_cases he : U.flowDelta n i z = 0
  · rw [he,abs_zero];positivity
  have hr := (U.region_upper n i hz (U.flow_region n i hz he)).1
  have ha := (U.coefficient_size n i (.inr rfl) hz).1
  have hm := ht.2.trans (mul_le_mul_of_nonneg_left hr (by positivity))
  rw [show U.flowDelta n i z =
    (U.α (n+1) i z-U.α n i z)*U.flow n z +
    U.α (n+1) i z*(U.flow (n+1) z-U.flow n z) +
    (U.γ (n+1) i z-U.γ n i z)*U.flow 0 z by unfold flowDelta localizedFlow; ring]
  refine (abs_add_le ..).trans ((add_le_add (abs_add_le ..) le_rfl).trans ?_)
  rw [abs_mul,abs_mul,abs_mul]
  have h₁ := mul_le_mul ht.1 hf (abs_nonneg _) (by positivity)
  have h₂ := mul_le_mul ha hv (abs_nonneg _) (by positivity)
  have h₃ := mul_le_mul hm hg (abs_nonneg _) (by positivity)
  refine (add_le_add ((add_le_add h₁ h₂).trans (le_mul_of_one_le_right
    (by positivity) hb)) h₃).trans_eq ?_
  unfold currentCost
  ring

theorem estimate_twelve (hp : 0 ≤ p) :
    Dynamic.Tuning.Localized p (currentCost P D.H.hi*Λ n*((radius i)⁻¹)^(1:ℝ)) (radius i)⁻¹
      (U.flowDelta n i) U.scale (U.ω n) (U.inverseCost p) U.law := by
  rw [rpow_one]
  filter_upwards [U.paid_values,U.flowDelta_bound n i] with z hz hd
  have hc := SmoothCut.pos P.ν
  have hl := (U.ℒ_bounds hz.fibre).1
  exact ⟨by unfold inverseCost; positivity,(U.ω_bounds n hz).1,hd,
    fun he => U.region_inverse n i hp hz (U.flow_region n i hz he)⟩

end Quadratic.Construction
end
end LSV.Calibration.CIR
