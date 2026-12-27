/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.PriceEnergy

/-!
# From the finite-dimensional velocity to log-density derivatives

The Lyapunov terms are kept together with the time derivative of U.
-/

open MeasureTheory Set Real
open LSV.Interval (Point SectionDerivative)
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace LSV.Calibration.V5
noncomputable section

variable {d : Data} {P : Potential d} {D : Directions d} {ι : Type} [Fintype ι]

namespace Stage
variable (A : Stage P ι) (φ : ι → smoothCompactTests)
  (hφ : A.test = fun i => boundedTest (φ i))
  (hL : (P.rate + 4*P.alpha) * d.T^2 ≤ A.L)
  (B : Bounds P D) (H : Target d)

include B H hL
theorem action_sum (z : Inputs d ι) (y : ℝ) :
    let t := (z.1:ℝ)
    let x := z.2.2
    (∑ i, z.2.1 i * A.action (φ i) z y) + A.L * P.Ut (t,y) =
      t^2 * A.priceAction φ z y +
      t^2 * (d.b (t,x,y) * A.vertical φ z y) +
      (t^2/2)*(d.eta (t,x,y)^2 * A.verticalSlope φ z y) +
      (t^2*√(A.multiplier z)) * (cross d t x y * rawMixed φ z y) +
      A.L * P.action t x y := by
  let w : Point := (z.1,z.2.2,y)
  let a := d.localRate z * A.weight z y
  have ha : 0 < A.multiplier z := mul_pos
    (H.amin_pos.trans_le (H.bounds _ (Ioc_subset_Icc_self z.1.property) _).1)
    (inv_pos.mpr (A.denominator_pos hL B z))
  have he (i : ι) :
      z.2.1 i * A.action (φ i) z y =
        a/2 * (z.2.1 i * dx (dx (φ i)) (z.2.2,y) - z.2.1 i * dx (φ i) (z.2.2,y)) +
        d.b w * (z.2.1 i * dy (φ i) (z.2.2,y)) +
        d.eta w^2/2 * (z.2.1 i * dy (dy (φ i)) (z.2.2,y)) +
        √(A.multiplier z) * cross d z.1 z.2.2 y * (z.2.1 i * dy (dx (φ i)) (z.2.2,y)) := by
    have hm : d.a (w.1,w.2.1) * d.normalized w / A.mean d.normalized z =
        A.multiplier z * d.normalized w := by unfold multiplier Data.localRate; dsimp [w]; ring
    unfold action
    dsimp only
    rw [hm,sqrt_mul ha.le]
    dsimp only [w,cross,a,weight,multiplier,Data.localRate]
    ring
  dsimp only
  simp_rw [he]
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_sub_distrib]
  dsimp only [priceAction,rawSecond,rawPrice,vertical,verticalSlope,rawMixed,trialSum,
    Function.comp_apply,Potential.action,w,a]
  have hp := z.1.property.1.ne'
  field_simp
  ring

omit B H hL in
theorem grade_priceAction (B : Bounds P D) (z : Inputs d ι) :
    Grade P z.1 1 (A.priceAction φ z) :=
  (((A.grade_weight B z).const_mul _).div_const 2).mul
    ((grade_rawSecond φ P z).sub (grade_rawPrice φ P z))

theorem generator_work (z : Inputs d ι) :
    let t := (z.1:ℝ)
    let x := z.2.2
    (∑ i, z.2.1 i * A.generator (φ i) z) + A.L * (∫ y, P.Ut (t,y) ∂A.law z) =
      t^2 * (∫ y, A.priceAction φ z y ∂A.law z) +
      t^2 * (∫ y, d.b (t,x,y) * A.vertical φ z y ∂A.law z) +
      (t^2/2)*(∫ y, d.eta (t,x,y)^2 * A.verticalSlope φ z y ∂A.law z) +
      (t^2*√(A.multiplier z)) * (∫ y, cross d t x y * rawMixed φ z y ∂A.law z) +
      A.L * (∫ y, P.action t x y ∂A.law z) := by
  have ht := Ioc_subset_Icc_self z.1.property
  have he (i : ι) := A.generator_eq hL B H (φ i) z
  have hi (i : ι) (_ : i ∈ Finset.univ) := (he i).1.const_mul (z.2.1 i)
  have it := A.integrable_grade hL (z := z) (Grade.fields P ht).2.2.1 (by decide)
  have ip := A.integrable_grade hL (z := z) (A.grade_priceAction φ B z) (by decide)
  have ib := A.integrable_grade hL (z := z)
    ((Grade.growth B.factor_growth.1 ht z.2.2).mul (A.grade_vertical φ z).1) (by decide)
  have iy := A.integrable_grade hL (z := z)
    ((Grade.growth B.factor_growth.2 ht z.2.2).mul (A.grade_vertical φ z).2) (by decide)
  have im := A.integrable_grade hL (z := z)
    ((B.grade_cross ht z.2.2).mul (grade_rawMixed φ P z)) (by decide)
  have iU := (A.drift_budget hL B z).1
  dsimp only
  simp_rw [fun i => (he i).2,← integral_const_mul]
  rw [← integral_finsetSum _ hi,← integral_add (integrable_finsetSum _ hi) (it.const_mul _),
    ← integral_add (ip.const_mul _) (ib.const_mul _),
    ← integral_add ((ip.const_mul _).fun_add (ib.const_mul _)) (iy.const_mul _),
    ← integral_add (((ip.const_mul _).fun_add (ib.const_mul _)).fun_add (iy.const_mul _))
      (im.const_mul _),
    ← integral_add ((((ip.const_mul _).fun_add (ib.const_mul _)).fun_add (iy.const_mul _)).fun_add
      (im.const_mul _)) (iU.const_mul _)]
  exact integral_congr_ae (ae_of_all _ (A.action_sum φ hL B H z))

end Stage
end
end LSV.Calibration.V5
