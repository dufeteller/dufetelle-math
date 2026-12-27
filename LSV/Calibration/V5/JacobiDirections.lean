/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.Jacobi

/-!
# The Jacobi correlation cancels a square root before differentiation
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


def scale := (data H).scale.c (0,0)

theorem scale_pos : 0 < scale H := (data H).scale.positive _

theorem derivative (c : ℝ) :
    SectionDerivative (I H) (fun y => c*J H y) (fun y => c*J' H y) := by
  refine ⟨_,EventuallyEq.rfl,fun _ _ _ _ => ?_,ae_of_all _ fun y => ?_⟩
  · exact (show ContDiff ℝ 1 (fun y : ℝ => c*J H y) by
      unfold J L R; fun_prop).contDiffOn.absolutelyContinuousOnInterval
  have hl : HasDerivAt (L H) 1 y := (hasDerivAt_id' y).sub_const _
  have hr : HasDerivAt (R H) (-1) y := (hasDerivAt_id' y).const_sub _
  convert (((hl.mul hr).div_const (divisor H)).const_mul c) using 1
  · rfl
  unfold J'
  ring

theorem direct (hy : y ∈ I H) :
    corr H y * √y = H.ρ*√(J H y) := by
  rw [corr,sqrt_div (J_pos H hy).le,mul_assoc,div_mul_cancel₀ _ (sqrt_pos_of_pos (pos H hy)).ne']

theorem orthogonal (hy : y ∈ I H) :
    √(1-corr H y^2) * √y = √(y-H.ρ^2*J H y) := by
  have hc := (corr_le H hy).trans_lt H.hr
  have hh : 0 ≤ 1-corr H y^2 := by nlinarith [sq_abs (corr H y),abs_nonneg (corr H y)]
  rw [← sqrt_mul hh,sub_mul,one_mul]
  have hd := congrArg (fun z : ℝ => z^2) (direct H hy)
  simp only [mul_pow,sq_sqrt (J_pos H hy).le,sq_sqrt (pos H hy).le] at hd
  rw [hd]

theorem cancellation (hy : y ∈ I H) :
    corr H y * (H.σ*√(J H y)) * √(y/scale H) = H.ρ*H.σ/√(scale H)*J H y := by
  rw [sqrt_div (pos H hy).le]
  have h := direct H hy
  calc
    _ = (corr H y*√y)*H.σ*√(J H y)/√(scale H) := by ring
    _ = H.ρ*H.σ/√(scale H)*(√(J H y))^2 := by rw [h];ring
    _ = _ := by rw [sq_sqrt (J_pos H hy).le]

def directions : Directions (data H) where
  l _ := 0
  aY w := H.σ^2*J' H w.2.2
  kY w := H.ρ*H.σ/√(scale H)*J' H w.2.2
  ml := measurable_const
  maY := by unfold J' L R; fun_prop
  mkY := by unfold J' L R; fun_prop
  logV := ae_of_all _ fun _ => ae_of_all _ fun y => sec_const univ (log (y/scale H))
  factor := ae_of_all _ fun t => ae_of_all _ fun x => by
    refine ⟨sec_change (derivative H (H.σ^2)) measurableSet_Ioo (fun y hy => ?_) (fun _ _ => rfl),
      sec_change (derivative H (H.ρ*H.σ/√(scale H))) measurableSet_Ioo
        (fun _ hy => (cancellation H hy).symm) (fun _ _ => rfl)⟩
    change _ = (H.σ*√(J H y))^2
    rw [mul_pow,sq_sqrt (J_pos H hy).le]

theorem mixed (t x : ℝ) (hy : y ∈ I H) :
    (directions H).mixed (t,x,y) = H.ρ*H.σ*J' H y / √y := by
  have hh := sqrt_pos_of_pos (pos H hy)
  have hc := sqrt_pos_of_pos (scale_pos H)
  change H.ρ*H.σ/√(scale H)*J' H y/√(y/scale H) = _
  rw [sqrt_div (pos H hy).le]
  field_simp

end Jacobi


end
end LSV.Calibration.V5
