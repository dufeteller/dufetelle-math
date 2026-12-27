/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.PriceCenter

/-!
# Price contribution in the entropy identity

Subtracting the compact derivative gives the price component of (45).
The correction has zero integral by Stage.price_parts.
-/

open MeasureTheory Set Real Filter
open LSV.Interval (testDx testDx_spec PriceBound)
open scoped ContDiff
open LSV.Interval (Point SectionDerivative)
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace LSV.Calibration.V5
noncomputable section

variable {d : Data} {P : Potential d} {D : Directions d} {ι : Type} [Fintype ι]

namespace Stage
variable (A : Stage P ι) (φ : ι → smoothCompactTests)
  (hφ : A.test = fun i => boundedTest (φ i))
  (v : ι → ℝ)
  (hL : (P.rate + 4*P.alpha) * d.T^2 ≤ A.L)
  {B : Bounds P D}

def priceAction (z : Inputs d ι) (y : ℝ) :=
  d.localRate z * A.weight z y / 2 * (rawSecond φ z y - rawPrice φ z y)

include hL in
theorem action_average {x : ℝ} (h : B.Good A.t x) :
    let z := A.input v x
    (∫ y, A.priceAction φ z y ∂A.law z) = d.a (A.t,x)/2 *
      (A.tiltedRate φ v D x - A.tiltedDx φ v x -
        ∫ y, A.weight z y * A.tiltCost φ z D y ∂A.law z) := by
  let z := A.input v x
  have hw := A.grade_weight B z
  have hi := A.integrable_grade hL (z := z) (hw.mul (grade_rawSecond φ P z)) (by decide)
  have hj := A.integrable_grade hL (z := z) (hw.mul (grade_rawPrice φ P z)) (by decide)
  have hk := A.integrable_grade hL (z := z)
    (hw.mul (A.grade_tiltCost φ (z := z) h)) (by decide)
  dsimp only
  rw [A.tilted_rate_centered φ v hL h,A.tilted_eq]
  simp only [mul_add]
  rw [integral_add hi hk,add_sub_right_comm,add_sub_cancel_right]
  unfold tiltMean
  rw [← integral_sub hi hj,← integral_const_mul]
  apply integral_congr_ae
  refine ae_of_all _ fun y => ?_
  dsimp only [priceAction,Data.localRate,z,input]
  ring

include hL in
theorem price_work_average {x : ℝ} (h : B.Good A.t x) (S : ℝ) :
    let z := A.input v x
    let a := d.a (A.t,x)
    (∫ y, A.priceWork φ z D (d.ax (A.t,x)) S y ∂A.law z) =
      (d.ax (A.t,x)+a+a*S)/2*(-A.shift φ v x) -
      a/2 * ∫ y, A.weight z y * A.tiltCost φ z D y ∂A.law z := by
  let z := A.input v x
  have hc := A.integrable_grade hL (z := z) (A.grade_centered φ z) (by decide)
  have hk := A.integrable_grade hL (z := z)
    ((A.grade_weight B z).mul (A.grade_tiltCost φ (z := z) h)) (by decide)
  dsimp only
  rw [← A.mean_centered φ v hL,← integral_const_mul,← integral_const_mul,
    ← integral_sub (hc.const_mul _) (hk.const_mul _)]
  apply integral_congr_ae
  refine ae_of_all _ fun y => ?_
  dsimp only [priceWork,tiltCost,Data.localRate,z,input]
  ring

include hφ hL in
theorem price_energy {x : ℝ} (h : B.Good A.t x) (S : ℝ) :
    let z := A.input v x
    A.scale * (∫ y, A.priceAction φ z y ∂A.law z) -
      d.a (A.t,x)/2 * (deriv (deriv (A.deviation v)) x - deriv (A.deviation v) x) -
      A.scale/2 * A.correction φ v D x S =
      A.scale * ∫ y, A.priceWork φ z D (d.ax (A.t,x)) S y ∂A.law z := by
  dsimp only
  rw [A.action_average φ v hL h,A.price_work_average φ v hL h,
    A.spatial_dxx φ hφ,A.spatial_dx φ hφ]
  dsimp only [correction,shiftRate,shift]
  ring

end Stage
end
end LSV.Calibration.V5
