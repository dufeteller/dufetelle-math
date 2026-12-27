/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.FluxRealWeight

/-!
# Hölder interpolation in the time and price variables for (17)
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5.Parabolic (Field)
open LSV.Interval (PriceDensity SectionDerivative)
open Flux (radius radius_pos radius_le radius_limit)
open LogApprox (law clock)
namespace Morrey

variable {T m p B s d : ℝ} {Q : ℝ → ProbabilityMeasure ℝ} {q : PriceDensity T Q}
  {n : ℕ} {f g J : Field}

theorem lower_power {a b t : ℝ} (ht : t ∈ Ioc 0 T)
    (hp : 0 < p) (hm : p ≤ m) (hn : p ≤ n) (h : |b| ≤ 2*|a|) :
    t^m * |b|^p ≤ (T^(m-p) * 2^p) * (1+|t*a|^(n:ℝ)) := by
  have ht' := ht.1
  have ht₀ := ht'.trans_le ht.2
  have ha : |t*a|^p ≤ 1 + |t*a|^(n:ℝ) := by
    rcases le_total |t*a| 1 with hl|hl
    · exact (Real.rpow_le_one (abs_nonneg _) hl hp.le).trans (le_add_of_nonneg_right (by positivity))
    exact (rpow_le_rpow_of_exponent_le hl hn).trans (le_add_of_nonneg_left zero_le_one)
  have he : t^m = t^(m-p)*t^p := by rw [← rpow_add ht',sub_add_cancel]
  rw [he]
  refine (mul_le_mul (mul_le_mul_of_nonneg_right
    (rpow_le_rpow ht'.le ht.2 (sub_nonneg.mpr hm)) (by positivity))
    (rpow_le_rpow (abs_nonneg _) h hp.le) (by positivity) (by positivity)).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left ha (by positivity))
  rw [abs_mul,abs_of_pos ht',mul_rpow (by norm_num : (0:ℝ) ≤ 2) (abs_nonneg _),
    mul_rpow ht'.le (abs_nonneg _)]
  ring

theorem Whole.interpolate (hf : Whole T Q n B f) (q : PriceDensity T Q) (hQ : Continuous Q)
    (ht : 0 < T) (hp : 0 < p) (hm : p ≤ m) (hn : p ≤ n)
    (hg : Measurable g) (h : ∀ z, |g z| ≤ 2*|f z|) :
    Dynamic.Budget (law (clock T m) q.q) (fun z => |g z|^p)
      (T^(m-p) * 2^p * (T+B)) := by
  rw [weighted_iff q hQ]
  have hb := ((price_one ht hQ).add (hf.price hQ)).scale
    (by positivity : 0 ≤ T^(m-p)*2^p)
  have hd : ∀ᵐ z ∂Fisher.occupation T Q hQ, z.1 ∈ Ioc 0 T := by
    rw [Fisher.occupation_eq q hQ]
    exact (withDensity_absolutelyContinuous _ _).ae_le (Fisher.dates T)
  obtain ⟨hi,hu⟩ := hb.dominate
    ((measurable_fst.pow_const m).mul
      ((continuous_abs.measurable.comp hg).pow_const p)).aestronglyMeasurable (by
      filter_upwards [hd] with z hz
      change |z.1^m * |g z|^p| ≤ _
      rw [abs_of_nonneg (mul_nonneg (rpow_nonneg hz.1.le m)
        (rpow_nonneg (abs_nonneg (g z)) p))]
      exact lower_power hz hp hm hn (h z))
  exact ⟨hi,(le_abs_self _).trans hu⟩

theorem bracket (hd : d ∈ Ioc (0:ℝ) 1) : ∃ n : ℕ, d ≤ radius n ∧ radius n ≤ 2*d := by
  have he : ∃ n, radius n < d := (radius_limit.eventually (gt_mem_nhds hd.1)).exists
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (show Nat.find he ≠ 0 by
    intro h
    have := Nat.find_spec he
    rw [h,radius,pow_zero] at this
    exact (not_lt.mpr hd.2) this)
  refine ⟨n,le_of_not_gt (Nat.find_min he (by omega)),?_⟩
  have := Nat.find_spec he
  rw [hn,radius,pow_succ] at this
  unfold radius
  linarith

theorem radius_factor (hd : 0 < d) {r : ℝ} (hl : d ≤ r) (hu : r ≤ 2*d)
    {a : ℝ} (ha : a ≤ 1) (x : ℝ) :
    |x/d^a| ≤ 2 * |x/r^a| := by
  have hr := hd.trans_le hl
  have h₁ : r^a ≤ 2*d^a := by
    rw [← div_le_iff₀ (rpow_pos_of_pos hd a),← div_rpow hr.le hd.le]
    refine (rpow_le_rpow_of_exponent_le ((one_le_div hd).mpr hl) ha).trans ?_
    rw [rpow_one,div_le_iff₀ hd]
    exact hu
  rw [abs_div,abs_div,abs_of_pos (rpow_pos_of_pos hd _),abs_of_pos (rpow_pos_of_pos hr _),
    ← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  exact (mul_le_mul_of_nonneg_left h₁ (abs_nonneg x)).trans_eq (by ring)

end Morrey

end
end LSV.Calibration.CIR
