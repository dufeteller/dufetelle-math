/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.DispersionFlow

/-!
# Square-root localization of the current in (10.12) under (10.16)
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

variable {c B H : ℝ}


def dispersionCost (P : Parameters) (u c : ℝ) :=
  2*binCost P*logCost P*(1+fee P u) + 4*binCost P*fee P u +
    (stepCost P+logCost P)*binCost P*√(stepCost P*C P.ν)*gateCost P u c

theorem flowDelta_dispersion (hc' : 0 < c) (hd : U.Dispersion c) : ∀ᵐ z ∂U.law,
    |U.flowDelta n i z| ≤ dispersionCost P D.H.hi c * Λ n * √((radius i)⁻¹) * |U.scale z| * U.ω n z := by
  filter_upwards [U.paid_values,U.coefficient_motion n i,U.flow_move n,U.flow_scale n,U.flow_dispersion hc' hd]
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
  have hs := SmoothCut.pos P.ν
  have hh := zero_lt_one.trans_le (coefficient_one P D.H.hi)
  have hy : 0 < gateCost P D.H.hi c := by unfold gateCost; positivity
  have hC : 0 < dispersionCost P D.H.hi c := by unfold dispersionCost;positivity
  rw [abs_of_pos hu]
  by_cases he : U.flowDelta n i z = 0
  · rw [he,abs_zero];positivity
  have hr := (U.band_gain n i hz (U.flow_region n i hz he))
  have ha := (U.coefficient_size n i (.inr rfl) hz).1
  have hm := (show (0:ℝ) ≤ U.ratio n z from le_trans (by norm_num) (U.ratio_bounds n hz).1)
  rw [show U.flowDelta n i z =
    (U.α (n+1) i z-U.α n i z)*U.flow n z +
    U.α (n+1) i z*(U.flow (n+1) z-U.flow n z) +
    (U.γ (n+1) i z-U.γ n i z)*U.flow 0 z by unfold flowDelta localizedFlow; ring]
  refine (abs_add_le ..).trans ((add_le_add (abs_add_le ..) le_rfl).trans ?_)
  rw [abs_mul,abs_mul,abs_mul]
  have h₁ := mul_le_mul ht.1 hf (abs_nonneg _) (by positivity)
  have h₂ := mul_le_mul ha hv (abs_nonneg _) (by positivity)
  have h₃ := mul_le_mul ht.2 hg (abs_nonneg _) (by positivity)
  have h₄ := mul_le_mul_of_nonneg_left hr (show 0 ≤
    (stepCost P+logCost P)*(binCost P*Λ n)*U.ω n z*gateCost P D.H.hi c*U.scale z by positivity)
  have h₅ := h₃.trans ((le_of_eq (by ring)).trans h₄)
  refine (add_le_add ((add_le_add h₁ h₂).trans (le_mul_of_one_le_right
    (by positivity) (Real.one_le_sqrt.mpr hb))) h₅).trans_eq ?_
  unfold dispersionCost
  ring

theorem dispersion_twelve (hc' : 0 < c) (hd' : U.Dispersion c) (hp : 0 ≤ p) :
    Dynamic.Tuning.Localized p (dispersionCost P D.H.hi c*Λ n*((radius i)⁻¹)^((1:ℝ)/2)) (radius i)⁻¹
      (U.flowDelta n i) U.scale (U.ω n) (U.inverseCost p) U.law := by
  rw [← sqrt_eq_rpow]
  filter_upwards [U.paid_values,U.flowDelta_dispersion n i hc' hd'] with z hz hd
  have hc := SmoothCut.pos P.ν
  have hl := (U.ℒ_bounds hz.fibre).1
  exact ⟨by unfold inverseCost; positivity,(U.ω_bounds n hz).1,hd,
    fun he => U.region_inverse n i hp hz (U.flow_region n i hz he)⟩

end Quadratic.Construction
end
end LSV.Calibration.CIR
