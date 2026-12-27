/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.CIRLoadingPotential

/-!
# Cancellation of square roots in the mixed coefficient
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
namespace CIRLoading

variable (H : Inputs) {p m y z : ℝ}


def scale := (data H).scale.c (0,0)

theorem scale_pos : 0 < scale H := (data H).scale.positive _

theorem affine (a b : ℝ) :
    SectionDerivative (Ioi 0) (fun y => a*y+b) (fun _ => a) := by
  refine ⟨_,EventuallyEq.rfl,fun _ _ _ _ => ?_,ae_of_all _ fun y => ?_⟩
  · exact (show ContDiff ℝ 1 (fun y : ℝ => a*y+b) by fun_prop).contDiffOn.absolutelyContinuousOnInterval
  simpa using (((hasDerivAt_id' y).const_mul a).add_const b)

theorem normalized_root (t x : ℝ) (hy : 0 < y) :
    √((data H).normalized (t,x,y)) = loading H y / √y / √(scale H) := by
  change √((loading H y)^2/y/scale H) = _
  rw [sqrt_div (by positivity),sqrt_div (sq_nonneg _),sqrt_sq (positive H hy).le]

def directions : Directions (data H) where
  l _ := 0
  aY _ := H.σ^2
  kY _ := H.ρ*H.σ*H.g₁ / √(scale H)
  ml := measurable_const
  maY := measurable_const
  mkY := measurable_const
  logV := ae_of_all _ fun _ => ae_of_all _ fun y => sec_const univ (log (variance H y/scale H))
  factor := ae_of_all _ fun t => ae_of_all _ fun x => by
    refine ⟨sec_change (affine (H.σ^2) 0) measurableSet_Ioi (fun y hy => ?_) (fun _ _ => rfl),
      sec_change (affine (H.ρ*H.σ*H.g₁/√(scale H)) (H.ρ*H.σ*H.g₂/√(scale H)))
        measurableSet_Ioi (fun y hy => ?_) (fun _ _ => rfl)⟩
    · change _ = (H.σ*√y)^2
      rw [mul_pow,sq_sqrt (le_of_lt hy),add_zero]
    rw [normalized_root H t x hy]
    change _ = H.ρ*(H.σ*√y)*(loading H y/√y/√(scale H))
    have hh := sqrt_pos_of_pos hy
    have hc := sqrt_pos_of_pos (scale_pos H)
    unfold loading
    field_simp

theorem mixed (t x : ℝ) (hy : 0 < y) :
    (directions H).mixed (t,x,y) = H.ρ*H.σ*H.g₁*√y/loading H y := by
  have hc := sqrt_pos_of_pos (scale_pos H)
  have hl := positive H hy
  rw [Directions.mixed,normalized_root H t x hy]
  change H.ρ*H.σ*H.g₁ / √(scale H) / _ = _
  field_simp

theorem mixed_bound (t x : ℝ) (hy : 0 < y) :
    (directions H).mixed (t,x,y)^2 ≤ H.σ^2*y⁻¹ := by
  have hh : |(directions H).mixed (t,x,y)| ≤ H.σ/√y := by
    have hl := positive H hy
    have hs := H.hs
    have hg := H.left
    rw [mixed H _ _ hy,abs_div,abs_of_pos hl,abs_mul,abs_mul,abs_mul,abs_of_pos hs,
      abs_of_nonneg hg,abs_of_nonneg (sqrt_nonneg _),div_le_div_iff₀ hl (sqrt_pos_of_pos hy),
      mul_assoc _ (√y),mul_self_sqrt hy.le]
    have hc := mul_le_of_le_one_left (show 0 ≤ H.σ*H.g₁*y by positivity) H.hr.le
    unfold loading
    linarith only [hc,mul_nonneg hs.le H.right]
  have hu := pow_le_pow_left₀ (abs_nonneg _) hh 2
  rwa [sq_abs,div_pow,sq_sqrt hy.le,div_eq_mul_inv] at hu

end CIRLoading

end
end LSV.Calibration.V5
