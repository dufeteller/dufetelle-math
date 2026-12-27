/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.JacobiInverse
import LSV.Calibration.V5.JacobiDirections

/-!
# Relative variance and diffusion powers with the Jacobi gap on either draw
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
namespace Jacobi

variable (H : Inputs) {t x y z p q : ℝ}


theorem gap_le (t x : ℝ) (hy : y ∈ I H) :
    gap H ≤ (data H).gap (t,x,y) := sub_le_sub_left (corr_le H hy) _

def c₁ := (gap H*H.σ^2)⁻¹
def c₂ := H.hi/gap H

theorem c₁_pos : 0 < c₁ H := inv_pos.mpr (mul_pos (gap_pos H) (sq_pos_of_pos H.hs))
theorem c₂_pos : 0 < c₂ H := div_pos (hi_pos H) (gap_pos H)

theorem diffusion (t x : ℝ) (hy : y ∈ I H) :
    ((data H).gap (t,x,y)*(data H).eta (t,x,y)^2)⁻¹ ≤ c₁ H * (J H y)⁻¹ := by
  have hg := gap_pos H
  have hj := J_pos H hy
  have hs := H.hs
  rw [c₁,← mul_inv]
  refine (inv_le_inv₀ (by
    have := hg.trans_le (gap_le H t x hy)
    change 0 < (data H).gap (t,x,y)*(H.σ*√(J H y))^2
    positivity) (by positivity)).mpr ?_
  change _ ≤ (data H).gap (t,x,y)*(H.σ*√(J H y))^2
  rw [mul_pow,sq_sqrt hj.le,mul_assoc]
  exact mul_le_mul_of_nonneg_right (gap_le H t x hy) (by positivity)

theorem relative (t x : ℝ) (hy : y ∈ I H) (hz : z ∈ I H) :
    (data H).ratio (t,x,y) z / (data H).gap (t,x,z) ≤ c₂ H * (J H z)⁻¹ := by
  have hg := gap_pos H
  have hj := J_pos H hz
  change y/z / (data H).gap (t,x,z) ≤ _
  rw [c₂,← div_eq_mul_inv,div_right_comm H.hi]
  exact div_le_div₀ (div_pos (hi_pos H) hj).le
    (div_le_div₀ (hi_pos H).le hy.2.le hj (J_le H z)) hg (gap_le H t x hz)

namespace Orders
variable {H} (O : Orders H)

theorem powers {β : ℝ} (hb : 1 < β) (hh : β < O.endpoint) :
    ∃ B : ℝ, 0 < B ∧ ∀ w ∈ (data H).domain, ∀ z ∈ (data H).I,
      ((data H).gap w * (data H).eta w^2)^(-β) +
        ((data H).ratio w z / (data H).gap (w.1,w.2.1,z))^β ≤
          B*(O.budget w.2.2 + O.budget z) := by
  have hp := zero_lt_one.trans hb
  have ha := c₁_pos H
  have hd := c₂_pos H
  have hf := O.factor_pos β
  let a := (c₁ H)^β * O.factor β
  let b := (c₂ H)^β * O.factor β
  have h₁ : 0 < a := by unfold a; positivity
  have h₂ : 0 < b := by unfold b; positivity
  refine ⟨a+b,by positivity,?_⟩
  rintro ⟨t,x,y⟩ hw z hz
  have hy : y ∈ I H := hw.2
  have hm := (gap_pos H).trans_le (gap_le H t x hy)
  have hn := (gap_pos H).trans_le (gap_le H t x hz)
  have he := rpow_le_rpow
    (inv_nonneg.mpr (mul_nonneg hm.le (sq_nonneg ((data H).eta (t,x,y)))))
    (diffusion H t x hy) hp.le
  rw [mul_rpow ha.le (inv_pos.mpr (J_pos H hy)).le] at he
  have hq := rpow_le_rpow (div_nonneg (div_pos (pos H hy) (pos H hz)).le hn.le)
    (relative H t x hy hz) hp.le
  rw [mul_rpow hd.le (inv_pos.mpr (J_pos H hz)).le] at hq
  have hu : ((data H).gap (t,x,y)*(data H).eta (t,x,y)^2)⁻¹^β ≤ a*O.budget y := by
    rw [show a = (c₁ H)^β * O.factor β from rfl,mul_assoc]
    exact he.trans (mul_le_mul_of_nonneg_left (O.inverse hy hp hh) (by positivity))
  have hv : ((data H).ratio (t,x,y) z / (data H).gap (t,x,z))^β ≤ b*O.budget z := by
    rw [show b = (c₂ H)^β * O.factor β from rfl,mul_assoc]
    exact hq.trans (mul_le_mul_of_nonneg_left (O.inverse hz hp hh) (by positivity))
  rw [rpow_neg (mul_nonneg hm.le (sq_nonneg _)),← inv_rpow (mul_nonneg hm.le (sq_nonneg _))]
  refine (add_le_add hu hv).trans ?_
  dsimp only
  linarith only [mul_nonneg h₁.le (zero_le_one.trans (O.one_budget hz)),
    mul_nonneg h₂.le (zero_le_one.trans (O.one_budget hy))]

end Orders

end Jacobi


end
end LSV.Calibration.V5
