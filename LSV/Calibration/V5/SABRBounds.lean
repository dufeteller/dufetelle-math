/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.SABRDirections

/-!
# SABR estimates throughout the range below m/4
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
open LSV.Interval (Point SectionDerivative)
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace LSV.Calibration.V5
noncomputable section

variable {d : Data} {P : Potential d} {D : Directions d} {ι : Type} [Fintype ι]

open LSV.Interval.Corollaries LSV.Interval.Corollaries.Powers
namespace SABR

variable (H : Inputs) {m y : ℝ} (hm : 4 < m)


theorem power {p : ℝ} (hy : 0 < y) (hp : -m ≤ p) (hp' : p ≤ m) :
    y^p ≤ W m m y := by
  rcases le_total 1 y with h|h
  · exact (rpow_le_rpow_of_exponent_le h hp').trans (large hy)
  exact (rpow_le_rpow_of_exponent_ge hy h hp).trans (small hy)

theorem ratio {z β : ℝ} (hy : 0 < y) (hz : 0 < z) (hb : 1 < β) (hb' : β < m/4) :
    (y^2/z^2)^β ≤ W m m y + W m m z := by
  have ha := power (m := m) (p := 4*β) hy (by linarith) (by linarith)
  have hc := power (m := m) (p := -(4*β)) hz (by linarith) (by linarith)
  rw [div_rpow (sq_nonneg _) (sq_nonneg _),← rpow_two,← rpow_two,
    ← rpow_mul hy.le,← rpow_mul hz.le,div_eq_mul_inv,← rpow_neg hz.le]
  have hs := sq_nonneg (y^(2*β)-z^(-(2*β)))
  rw [sub_sq,← rpow_two (y^_),← rpow_two (z^_),← rpow_mul hy.le,
    ← rpow_mul hz.le,show 2*β*2 = 4*β by ring,show -(2*β)*2 = -(4*β) by ring] at hs
  linarith only [hs,ha,hc,one (q := m) (p := m) hy,one (q := m) (p := m) hz]

theorem powers {β : ℝ} (hb : 1 < β) (hb' : β < m/4) :
    ∃ B > (0:ℝ), ∀ w ∈ (data H).domain, ∀ z ∈ (data H).I,
      ((data H).gap w * (data H).eta w^2)^(-β) +
        ((data H).ratio w z / (data H).gap (w.1,w.2.1,z))^β ≤
        B*((potential H hm).R (w.1,w.2.2) + (potential H hm).R (w.1,z)) := by
  let g := 1-|H.ρ|
  have hg : 0 < g := sub_pos.mpr H.hr
  have hs := H.hs
  refine ⟨(g*H.σ^2)^(-β)+g^(-β),by positivity,fun w hw z hz => ?_⟩
  have hy : 0 < w.2.2 := hw.2
  have h : 0 < z := hz
  change (g*(H.σ*w.2.2)^2)^(-β)+(w.2.2^2/z^2/g)^β ≤
    _*(W m m w.2.2 + W m m z)
  rw [mul_pow,← mul_assoc,mul_rpow (by positivity) (sq_nonneg _),
    ← rpow_two w.2.2,← rpow_mul hy.le,div_rpow (by positivity) hg.le,
    div_eq_mul_inv ((w.2.2^(2:ℝ)/z^2)^β),← rpow_neg hg.le,mul_comm _ (g^(-β)),add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left
    ((power hy (by linarith : -m ≤ 2*(-β)) (by linarith)).trans
      (le_add_of_nonneg_right (zero_le_one.trans (one h)))) (by positivity))
    (mul_le_mul_of_nonneg_left (by rw [rpow_two]; exact ratio hy h hb hb') (by positivity))

end SABR

end
end LSV.Calibration.V5
