/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.CriticalMajorant

/-!
# The two terms in the difference of the squared compensated norms
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5 (tests penalty penalty_pos)
variable {D : Market} {P : Parameters} {μ : ProbabilityMeasure (ℝ × ℝ)}
  {φ : ℕ → smoothCompactTests}

namespace Sequence
variable (F : Sequence D P μ φ)

open LSV.Interval (Cylinder Model)

open LSV.Interval (Strong point measurable_point)

namespace Limit
variable {F} (L : F.Limit)

variable {i : Axis} {m : Mode} {G : Cylinder → ℝ} {r R : ℝ}

open Physical
variable {z : ℝ × ℝ}

variable {L} {S : Strip D} {a : ℝ → ℝ} {t x u : ℝ}

variable {c : Convention D} {K : ℝ≥0} {W : ℝ × ℝ → ℝ} {B : ℝ}

variable {C : ℝ} {n : ℕ}


def pairing (L : F.Limit) (n : ℕ) (t x u v y : ℝ) :=
  multiplier P (radius n) y * L.root .price ((t,v),y) *
    (L.root .price ((t,x),y)-L.root .price ((t,u),y))

theorem increment_nonneg (L : F.Limit) (t x u : ℝ) (n : ℕ) :
    ∀ᵐ y ∂ray, 0 ≤ L.increment (gate n) t x u y :=
  (ae_restrict_mem measurableSet_Ioi).mono fun _ hy => mul_nonneg (gate_bounds n hy).1 (sq_nonneg _)

theorem Critical.pair {v : ℝ} (h : L.Critical C (t,v)) (hn : 0 < n)
    (hs : massConstant P C * step n^2 ≤ 1/2) (hi : Integrable (L.increment (gate n) t x u) ray) :
    Integrable (L.pairing n t x u v) ray ∧
    |∫ y, L.pairing n t x u v y ∂ray| ≤
      √(gain P C n * ∫ y, L.increment (gate n) t x u y ∂ray) * L.cut (radius n) (t,v) := by
  have hm (x : ℝ) : Measurable (fun y => L.root .price ((t,x),y)) :=
    (L.root_measurable .price).comp (measurable_const.prodMk measurable_id)
  have he : Measurable (L.pairing n t x u v) :=
    ((multiplier_measurable P _).mul (hm v)).mul ((hm x).sub (hm u))
  have hp := L.increment_nonneg t x u n
  obtain ⟨hb,hc⟩ := integral_product_bound (h.toFibre.majorant_integrable n) hi
    he.aestronglyMeasurable (by
      filter_upwards [hp,h.toFibre.majorant_bound n] with y hy hh
      refine ⟨h.toFibre.majorant_nonneg n y,hy,?_⟩
      rw [pairing,mul_pow,increment,← mul_assoc]
      exact mul_le_mul_of_nonneg_right hh (sq_nonneg _))
  have hd := integral_nonneg_of_ae hp
  have hg := gain_nonneg P h.large n
  have hh : 0 ≤ L.cut (radius n) (t,v) := sqrt_nonneg _
  refine ⟨hb,le_of_sq_le_sq ?_ (by positivity)⟩
  rw [sq_abs,mul_pow,sq_sqrt (mul_nonneg hg hd)]
  exact (hc.trans (mul_le_mul_of_nonneg_right (h.majorant_total hn hs) hd)).trans_eq (by ring)

theorem cancel_sum {a b d X Y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (hx : |X| ≤ √d*a) (hy : |Y| ≤ √d*b) (he : a^2-b^2 = X+Y) :
    (a-b)^2 ≤ d := by
  rcases (add_nonneg ha hb).eq_or_lt with h|h
  · simpa [show a-b = 0 by linarith] using hd
  have hh : |a-b| ≤ √d := by
    apply le_of_mul_le_mul_right _ h
    rw [← abs_of_pos h,← abs_mul,mul_comm (a-b),← sq_sub_sq,he,abs_of_pos h,mul_add]
    exact (abs_add_le ..).trans (add_le_add hx hy)
  exact (sq_abs _).symm.le.trans ((pow_le_pow_left₀ (abs_nonneg _) hh 2).trans_eq (sq_sqrt hd))

theorem critical_contraction (ax : L.Critical C (t,x)) (au : L.Critical C (t,u))
    (hn : 0 < n) (hs : massConstant P C * step n^2 ≤ 1/2)
    (hi : Integrable (L.increment (gate n) t x u) ray) :
    (L.cut (radius n) (t,x)-L.cut (radius n) (t,u))^2 ≤
      gain P C n * ∫ y, L.increment (gate n) t x u y ∂ray := by
  obtain ⟨hx,px⟩ := ax.pair hn hs hi
  obtain ⟨hu,pu⟩ := au.pair hn hs hi
  have hd := integral_nonneg_of_ae (L.increment_nonneg t x u n)
  refine cancel_sum (sqrt_nonneg _) (sqrt_nonneg _)
    (mul_nonneg (gain_nonneg P ax.large n) hd) px pu ?_
  have hr := radius_pos n
  rw [ax.toFibre.cut_square hr,au.toFibre.cut_square hr,
    ← integral_sub (ax.toFibre.cut_integrable hr) (au.toFibre.cut_integrable hr),
    ← integral_add hx hu]
  apply integral_congr_ae
  filter_upwards with y
  unfold pairing
  ring

end Limit

end Sequence

end
end LSV.Calibration.CIR
