/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.SABR

/-!
# The two constant entropy coefficients of lognormal SABR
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


def scale := (data H).scale.c (0,0)

theorem quadratic (c : ℝ) :
    SectionDerivative (Ioi 0) (fun y => c*y^2) (fun y => 2*c*y) := by
  refine ⟨_,EventuallyEq.rfl,fun _ _ _ _ => ?_,ae_of_all _ fun y => ?_⟩
  · exact (show ContDiff ℝ 1 (fun y : ℝ => c*y^2) by fun_prop).contDiffOn.absolutelyContinuousOnInterval
  convert (hasDerivAt_pow 2 y).const_mul c using 1
  norm_num
  ring

def directions : Directions (data H) where
  l _ := 0
  aY w := 2*H.σ^2*w.2.2
  kY w := 2*(H.ρ*H.σ / √(scale H))*w.2.2
  ml := measurable_const
  maY := by fun_prop
  mkY := by fun_prop
  logV := ae_of_all _ fun _ => ae_of_all _ fun y => sec_const univ (log (y^2/scale H))
  factor := ae_of_all _ fun _ => ae_of_all _ fun _ => by
    refine ⟨sec_change (quadratic (H.σ^2)) measurableSet_Ioi (fun y _ => ?_) (fun _ _ => rfl),
      sec_change (quadratic (H.ρ*H.σ / √(scale H))) measurableSet_Ioi (fun y hy => ?_) (fun _ _ => rfl)⟩
    · exact (mul_pow ..).symm
    change _ = H.ρ*(H.σ*y)*√(y^2/scale H)
    rw [sqrt_div (sq_nonneg _),Real.sqrt_sq (le_of_lt hy)]
    ring

theorem drift (w : Point) (hw : w ∈ (data H).domain) :
    (directions H).drift w = -H.σ := by
  have hs := H.hs
  have hy : 0 < w.2.2 := hw.2
  change (0-2*H.σ^2*w.2.2/2)/(H.σ*w.2.2) = _
  field_simp
  ring

theorem mixed (w : Point) (hw : w ∈ (data H).domain) :
    (directions H).mixed w = 2*H.ρ*H.σ := by
  have hy : 0 < w.2.2 := hw.2
  have hc : 0 < scale H := (data H).scale.positive _
  change 2*(H.ρ*H.σ / √(scale H))*w.2.2 / √(w.2.2^2/scale H) = _
  rw [sqrt_div (sq_nonneg _),sqrt_sq hy.le]
  field_simp

end SABR

end
end LSV.Calibration.V5
