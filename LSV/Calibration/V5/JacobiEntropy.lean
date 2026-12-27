/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.JacobiPowers

/-!
# The Jacobi entropy numerator extends to the closed interval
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


def numerator (y : ℝ) :=
  (H.κ*(H.θ-y)-H.σ^2*J' H y/2)^2/H.σ^2+(H.ρ*H.σ*J' H y)^2

theorem pointwise (t x : ℝ) (hy : y ∈ I H) :
    (directions H).drift (t,x,y)^2+(directions H).mixed (t,x,y)^2 ≤
      numerator H y * (J H y)⁻¹ := by
  rw [mixed H _ _ hy]
  change ((H.κ*(H.θ-y)-H.σ^2*J' H y/2)/(H.σ*√(J H y)))^2 +
    (H.ρ*H.σ*J' H y/√y)^2 ≤ _
  rw [div_pow,mul_pow,sq_sqrt (J_pos H hy).le,div_pow,sq_sqrt (pos H hy).le,
    numerator,← div_eq_mul_inv,add_div,div_div]
  exact add_le_add le_rfl (div_le_div_of_nonneg_left (sq_nonneg _) (J_pos H hy) (J_le H y))

theorem closed_bound (f : ℝ → ℝ) (hc : Continuous f) :
    ∃ B : ℝ, 0 < B ∧ ∀ y ∈ I H, f y ≤ B := by
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hc.continuousOn : ContinuousOn f (Icc H.lo H.hi))
  refine ⟨|B|+1,by positivity,fun y hy => ?_⟩
  have he := hB y ⟨hy.1.le,hy.2.le⟩
  rw [Real.norm_eq_abs] at he
  linarith [le_abs_self (f y),le_abs_self B]

namespace Orders
variable {H} (O : Orders H)

theorem entropy :
    ∃ B : ℝ, 0 < B ∧ ∀ t x : ℝ, ∀ y ∈ I H,
      ((directions H).drift (t,x,y)^2+(directions H).mixed (t,x,y)^2) /
        (data H).gap (t,x,y) ≤ B*O.budget y := by
  obtain ⟨B,hB,h⟩ := closed_bound H (numerator H) (by unfold numerator J' L R;fun_prop)
  have hg := gap_pos H
  have hf := O.factor_pos 1
  refine ⟨B*O.factor 1/gap H,by positivity,fun t x y hy => ?_⟩
  have hi := O.inverse hy one_pos O.endpoint_one
  rw [rpow_one] at hi
  rw [div_mul_eq_mul_div,mul_assoc]
  have hu := (pointwise H t x hy).trans
    (mul_le_mul (h y hy) hi (inv_pos.mpr (J_pos H hy)).le hB.le)
  exact div_le_div₀ ((by positivity : 0 ≤ (directions H).drift (t,x,y)^2+
    (directions H).mixed (t,x,y)^2).trans hu) hu hg (gap_le H t x hy)

theorem growth {h : ℝ} (hh : 1 < h) :
    ∃ B : ℝ, 0 < B ∧ ∀ t x : ℝ, ∀ y ∈ I H,
      (|(data H).b (t,x,y)|+(data H).eta (t,x,y)^2)^h ≤ B*O.budget y := by
  obtain ⟨B,hB,h'⟩ := closed_bound H (fun y => |H.κ*(H.θ-y)|+(H.σ*√(J H y))^2)
    (by unfold J L R;fun_prop)
  refine ⟨B^h,by positivity,fun t x y hy => ?_⟩
  exact (rpow_le_rpow (by positivity) (h' _ hy) (zero_lt_one.trans hh).le).trans
    (le_mul_of_one_le_right (by positivity) (O.one_budget hy))

end Orders

end Jacobi


end
end LSV.Calibration.V5
