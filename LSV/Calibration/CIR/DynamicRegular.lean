/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.DynamicTransfer

/-!
# The regular quotient estimate from the inverse moment and the second moment
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

namespace Dynamic
open Flux (radius radius_pos radius_le)
variable {p w ξ r B c N L K A η b ε : ℝ}

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {f g u v D : Ω → ℝ}

variable {M J X ℒ G : Ω → ℝ} {a x y z : ℝ}


namespace Tuning
variable (S : Tuning p w ξ)

include S in
theorem index (hw : w = 1) : 1 < p := by
  have hh := S.moment
  have hb : S.b < 1/2 := by linarith [S.room,one_div_pos.mpr S.P_pos]
  by_contra! h
  nlinarith [S.positive,S.small.1]

theorem room_regular (hw : w = 1) : 1/S.P+1/2+1/p ≤ 1 := by
  have hp := S.index hw
  have he : 1/p ≤ S.b :=
    (div_le_iff₀ (by linarith : 0 < p)).mpr (by linarith [S.moment,S.small.1])
  linarith [S.room]

theorem regular_point (hw : w = 1) (hn : 0 < N) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 < z) :
    x*y/z ≤ N^(1/p)*(1+x^S.P+y^2+z^(-p)/N) := by
  let H := 1+x^S.P+y^2+z^(-p)/N
  have hp := S.index hw
  have hp' : 0 < p := by linarith
  have ht := S.P_pos
  have he : 1 ≤ H := by unfold H; linarith [rpow_nonneg hx S.P,sq_nonneg y,div_pos (rpow_pos_of_pos hz (-p)) hn]
  have hh := zero_lt_one.trans_le he
  have h₁ : x ≤ H^(1/S.P) := by
    have hu : x^S.P ≤ H := by unfold H; linarith [sq_nonneg y,div_pos (rpow_pos_of_pos hz (-p)) hn]
    have hv := rpow_le_rpow (rpow_nonneg hx _) hu (by positivity : 0 ≤ 1/S.P)
    rwa [← rpow_mul hx,mul_one_div_cancel ht.ne',rpow_one] at hv
  have h₂ : y ≤ H^((1:ℝ)/2) := by
    have hu : y^2 ≤ H := by unfold H; linarith [rpow_nonneg hx S.P,div_pos (rpow_pos_of_pos hz (-p)) hn]
    simpa only [sqrt_sq hy,sqrt_eq_rpow] using sqrt_le_sqrt hu
  have h₃ : z⁻¹ ≤ H^(1/p)*N^(1/p) := by
    have hu : z^(-p)/N ≤ H := by unfold H; linarith [rpow_nonneg hx S.P,sq_nonneg y]
    have hv := rpow_le_rpow (by positivity) ((div_le_iff₀ hn).mp hu) (by positivity : 0 ≤ 1/p)
    rwa [← rpow_mul hz.le,neg_mul,mul_one_div_cancel hp'.ne',rpow_neg_one,
      mul_rpow hh.le hn.le] at hv
  rw [div_eq_mul_inv]
  apply (mul_le_mul (mul_le_mul h₁ h₂ hy (by positivity)) h₃ (by positivity) (by positivity)).trans
  rw [← mul_assoc,← rpow_add hh,← rpow_add hh,mul_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (rpow_le_rpow_of_exponent_le he (S.room_regular hw)).trans (rpow_one H).le

theorem regular_budget (hw : w = 1) (hn : 0 < N)
    (ht : Budget μ (fun _ => 1) K) (hj : Budget μ (fun z => J z^S.P) K)
    (hm : Budget μ (fun z => M z^2) K) (hl : Budget μ (fun z => ℒ z^(-p)) (K*N))
    (h : ∀ᵐ z ∂μ, 0 ≤ J z ∧ 0 ≤ M z ∧ 0 < ℒ z)
    (he : AEStronglyMeasurable (fun z => J z*M z/ℒ z) μ) :
    Budget μ (fun z => J z*M z/ℒ z) (4*K*N^(1/p)) := by
  have hi := (((ht.add hj).add hm).add (hl.divide hn)).scale (rpow_nonneg hn.le (1/p))
  obtain ⟨hu,hv⟩ := hi.dominate he (by
    filter_upwards [h] with z hz
    obtain ⟨h₁,h₂,h₃⟩ := hz
    rw [abs_of_nonneg (by positivity)]
    exact S.regular_point hw hn h₁ h₂ h₃)
  exact ⟨hu,((le_abs_self _).trans hv).trans (le_of_eq (by ring))⟩

end Tuning

end Dynamic

end
end LSV.Calibration.CIR
