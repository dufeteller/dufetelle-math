/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.PriceCurvature
import LSV.Calibration.CIR.PriceSquare

/-!
# The two centering identities for the actual price current
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5 (boundedTest)
namespace Stage
variable {ι : Type} [Fintype ι] (A : Stage ι)

variable (t : Ioi (0:ℝ)) (v : ι → ℝ)

theorem testX_slope (x : ℝ) {y : ℝ} (hy : 0 < y) :
    A.testX (t,v,x) y = A.U.mode.w y * (A.horizontal t v).slope x y := by
  let w : Inputs ι := (t,v,x)
  have ht : 0 < t.val := t.property
  have hw := (A.U.mode.bounds hy).1
  change (jet (V5.dx ∘ A.test) w y - A.slopeX w)/t.val =
    A.U.mode.w y * ((A.dx v (x,y) - A.slopeX w)/(t.val*A.U.mode.w y))
  rw [show A.dx v (x,y) = jet (V5.dx ∘ A.test) w y from A.dx_eq w y]
  field_simp

variable (hw : A.U.mode = .weighted)

def center (x : ℝ) := (A.horizontal t v).center x hw

theorem testX_center (x : ℝ) {y : ℝ} (hy : 0 < y) :
    A.testX (t,v,x) y = A.U.mode.w y * ((A.center t v hw x).H y - (A.center t v hw x).d) := by
  let C := A.horizontal t v
  rw [A.testX_slope t v x hy]
  change A.U.mode.w y * C.slope x y = A.U.mode.w y * (C.H x y - (C.center x hw).d)
  erw [C.H_eq,C.center_d,add_sub_cancel_right]

theorem current_eq (x : ℝ) : A.current t v x = -(A.center t v hw x).d := by
  let S := A.slice (t,v,x)
  let F := A.center t v hw x
  have he : (A.horizontal t v).average (A.priceProbe t v) x =
      ∫ y, S.u y*y*S.mode.w y*(F.H y-F.d) ∂ray := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    change S.u y * (y*A.testX (t,v,x) y) = _
    rw [A.testX_center t v hw x hy]
    simp only [← mul_assoc]
    rfl
  change (A.horizontal t v).average (A.priceProbe t v) x / S.M = -F.d
  erw [he,F.centered_d.2]
  have := S.M_pos
  field_simp
  rw [mul_comm F.d]
  rfl

theorem current_derivative (x : ℝ) :
    deriv (A.current t v) x = A.bend t v x + (A.center t v hw x).X + (A.center t v hw x).Z := by
  let w : Inputs ι := (t,v,x)
  let S := A.slice w
  let C := A.horizontal t v
  let F := A.center t v hw x
  let P := A.priceProbe t v
  have he : C.centeredFlow P x =ᵐ[ray] fun y =>
      S.u y * (y*A.testXX w y) + S.u y*y*S.mode.w y*(F.H y*(F.H y-F.d)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    change S.u y * (F.H y * (y*A.testX (t,v,x) y) + y*A.testXX w y) = _
    rw [A.testX_center t v hw x hy]
    change S.u y * (F.H y * (y*(S.mode.w y*(F.H y-F.d))) + y*A.testXX w y) = _
    ring
  change deriv (C.quotient P) x =
    (∫ y, S.u y * (y*A.testXX w y) ∂ray)/S.M + F.X + F.Z
  erw [(C.quotient_diff P x).2.deriv,integral_congr_ae he,
    integral_add (A.jets_integrable t v x).2 F.covariance.1,F.covariance.2]
  change (_ + S.M*(F.X+F.Z))/S.M = _
  rw [add_div,mul_div_cancel_left₀ _ S.M_pos.ne',add_assoc]

theorem price_correction (x a J : ℝ) :
    A.pricePart t v a x = (A.center t v hw x).priceWork a J +
      Score.change (A.current t v) a J x / 2 := by
  rw [pricePart,Center.price_eq,Score.change,A.current_eq t v hw,A.current_derivative t v hw]
  ring

end Stage

end
end LSV.Calibration.CIR
