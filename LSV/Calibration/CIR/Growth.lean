/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.WeightedBarrier
import LSV.Calibration.CIR.PlainBarrier
import LSV.Calibration.CIR.Suppression

/-!
# Polynomial growth at infinity and admissible singularities at the CIR boundary
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

namespace Mode
variable (m : Mode)

def radius (y : ℝ) := max (1+y) (m.w y)⁻¹

theorem radius_one {y : ℝ} (hy : 0 < y) : 1 ≤ m.radius y :=
  le_max_of_le_left (by linarith)

theorem radius_linear (y : ℝ) : 1+y ≤ m.radius y := le_max_left ..

theorem radius_inverse (y : ℝ) : (m.w y)⁻¹ ≤ m.radius y := le_max_right ..

theorem radius_factor {y : ℝ} (hy : 0 < y) : y⁻¹ ≤ weighted.radius y := by
  refine le_trans ?_ (weighted.radius_inverse y)
  rw [w,inv_div]
  exact (inv_le_iff_one_le_mul₀ hy).mpr (by rw [div_mul_cancel₀ _ hy.ne']; linarith)

structure Growth (f : ℝ → ℝ) : Prop where
  measurable : Measurable f
  bound : ∃ (n : ℕ) (K : ℝ), 0 < K ∧ ∀ y > 0, |f y| ≤ K*m.radius y^n

namespace Growth
variable {m} {f g : ℝ → ℝ}

theorem bounded (hm : Measurable f) {K : ℝ} (h : ∀ y > 0, |f y| ≤ K) : m.Growth f :=
  ⟨hm,0,|K|+1,by positivity,fun y hy => by rw [pow_zero,mul_one]; linarith [h y hy,le_abs_self K]⟩

theorem const (a : ℝ) : m.Growth (fun _ => a) :=
  bounded measurable_const (fun _ _ => le_rfl)

theorem id : m.Growth (fun y => y) := by
  refine ⟨measurable_id,1,1,one_pos,fun y hy => ?_⟩
  rw [abs_of_pos hy,one_mul,pow_one]
  exact (le_add_of_nonneg_left zero_le_one).trans (m.radius_linear y)

theorem inv_weight : m.Growth (fun y => (m.w y)⁻¹) := by
  refine ⟨m.measurable.inv,1,1,one_pos,fun y hy => ?_⟩
  rw [abs_of_pos (inv_pos.mpr (m.bounds hy).1),one_mul,pow_one]
  exact m.radius_inverse y

theorem weight : m.Growth m.w :=
  bounded m.measurable (K := 1) (fun y hy => by
    rw [abs_of_pos (m.bounds hy).1]; exact (m.bounds hy).2)

theorem add (h : m.Growth f) (k : m.Growth g) : m.Growth (fun y => f y + g y) := by
  obtain ⟨n,C,hC,hc⟩ := h.bound
  obtain ⟨p,D,hD,hd⟩ := k.bound
  refine ⟨h.measurable.add k.measurable,n+p,C+D,by positivity,fun y hy => ?_⟩
  rw [add_mul]
  exact (abs_add_le ..).trans (add_le_add
    ((hc y hy).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (m.radius_one hy) (Nat.le_add_right ..)) hC.le))
    ((hd y hy).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (m.radius_one hy) (Nat.le_add_left ..)) hD.le)))

theorem neg (h : m.Growth f) : m.Growth (fun y => -f y) := by
  obtain ⟨n,C,hC,hc⟩ := h.bound
  exact ⟨h.measurable.neg,n,C,hC,fun y hy => by rw [abs_neg]; exact hc y hy⟩

theorem sub (h : m.Growth f) (k : m.Growth g) : m.Growth (fun y => f y - g y) := h.add k.neg

theorem mul (h : m.Growth f) (k : m.Growth g) : m.Growth (fun y => f y * g y) := by
  obtain ⟨n,C,hC,hc⟩ := h.bound
  obtain ⟨p,D,hD,hd⟩ := k.bound
  refine ⟨h.measurable.mul k.measurable,n+p,C*D,by positivity,fun y hy => ?_⟩
  rw [abs_mul,pow_add,mul_mul_mul_comm C D]
  exact mul_le_mul (hc y hy) (hd y hy) (abs_nonneg _) ((abs_nonneg _).trans (hc y hy))

theorem div_const (h : m.Growth f) (c : ℝ) : m.Growth (fun y => f y / c) := by
  simp_rw [div_eq_mul_inv]
  exact h.mul (const _)

theorem sq (h : m.Growth f) : m.Growth (fun y => f y^2) := by
  simp_rw [pow_two]
  exact h.mul h

theorem pow_of_le (hf : Measurable f) (hh : ∀ y > 0, 0 ≤ f y ∧ f y ≤ m.radius y)
    {p : ℝ} (hp : 0 ≤ p) : m.Growth (fun y => f y ^ p) := by
  obtain ⟨n,hn⟩ := exists_nat_ge p
  refine ⟨hf.pow_const _,n,1,one_pos,fun y hy => ?_⟩
  rw [abs_of_nonneg (rpow_nonneg (hh y hy).1 _),one_mul]
  exact (rpow_le_rpow (hh y hy).1 (hh y hy).2 hp).trans
    ((rpow_le_rpow_of_exponent_le (m.radius_one hy) hn).trans_eq (rpow_natCast _ _))

theorem shifted {p : ℝ} (hp : 0 ≤ p) : m.Growth (fun y => (1+y)^p) :=
  pow_of_le (f := fun y => 1+y) (measurable_const.add measurable_id)
    (fun y hy => ⟨by positivity,m.radius_linear y⟩) hp

theorem power {p : ℝ} (hp : 0 ≤ p) : m.Growth (fun y => y^p) :=
  pow_of_le (f := fun y => y) measurable_id (fun y hy => ⟨hy.le,by linarith [m.radius_linear y]⟩) hp

theorem weighted_power (p : ℝ) : weighted.Growth (fun y => y^p) := by
  rcases le_total 0 p with hp|hp
  · exact power hp
  obtain ⟨_,n,C,hC,h⟩ := pow_of_le (f := fun y => y⁻¹) measurable_id.inv
    (fun y hy => ⟨(inv_pos.mpr hy).le,radius_factor hy⟩) (neg_nonneg.mpr hp)
  refine ⟨measurable_id.pow_const _,n,C,hC,fun y hy => ?_⟩
  have he := h y hy
  rwa [inv_rpow hy.le,rpow_neg hy.le,inv_inv] at he

end Growth
end Mode

end
end LSV.Calibration.CIR
