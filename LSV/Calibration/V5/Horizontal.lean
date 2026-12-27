/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.Vertical
import LSV.Calibration.V5.FibreEstimate

/-!
# The two price centerings and the unweighted squares

The score entering the quadratic form is centered under the variance
tilt. Its additive constant disappears in the mixed integration by parts.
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

def rawPrice (φ : ι → smoothCompactTests) (z : Inputs d ι) (y : ℝ) :=
  trialSum (dx ∘ φ) z y / (z.1:ℝ)^2

def weight (z : Inputs d ι) (y : ℝ) :=
  d.normalized (z.1,z.2.2,y) / A.mean d.normalized z

def ordinary (z : Inputs d ι) (y : ℝ) :=
  rawPrice φ z y - ∫ w, rawPrice φ z w ∂A.law z

def tiltMean (z : Inputs d ι) :=
  ∫ w, A.weight z w * rawPrice φ z w ∂A.law z

def centered (z : Inputs d ι) (y : ℝ) := rawPrice φ z y - A.tiltMean φ z

def horizontal (z : Inputs d ι) (y : ℝ) :=
  √(d.localRate z * A.weight z y) * A.centered φ z y

theorem grade_rawPrice (P : Potential d) (z : Inputs d ι) :
    Grade P z.1 0 (rawPrice φ z) :=
  (grade_trial (dx ∘ φ) z P).div_const _

theorem grade_centered (z : Inputs d ι) : Grade P z.1 0 (A.centered φ z) :=
  (grade_rawPrice φ P z).sub (Grade.const _)

include B in
theorem grade_weight (z : Inputs d ι) : Grade P z.1 1 (A.weight z) :=
  (Grade.growth B.variance_growth.1 (Ioc_subset_Icc_self z.1.property) z.2.2).div_const _

include hL B in
theorem weight_pos (z : Inputs d ι) {y : ℝ} (hy : y ∈ d.I) : 0 < A.weight z y :=
  div_pos (div_pos (d.V_pos _ (Ioc_subset_Icc_self z.1.property) _ _ hy)
    (d.scale.positive _)) (A.denominator_pos hL B z)

include hL B in
theorem unit_weight (z : Inputs d ι) : (∫ y, A.weight z y ∂A.law z) = 1 := by
  unfold weight
  rw [integral_div,← mean_law]
  exact div_self (A.denominator_pos hL B z).ne'

include hL B in
theorem centerings (z : Inputs d ι) :
    (∫ y, A.ordinary φ z y ∂A.law z) = 0 ∧
    (∫ y, A.weight z y * A.centered φ z y ∂A.law z) = 0 ∧
    (∀ y, A.centered φ z y = A.ordinary φ z y -
      ∫ w, A.weight z w * A.ordinary φ z w ∂A.law z) := by
  have hw := A.integrable_grade hL (z := z) (A.grade_weight B z) (by decide)
  have hr := A.integrable_grade hL (z := z) (grade_rawPrice φ P z) (by decide)
  have hp := A.integrable_grade hL (z := z)
    ((A.grade_weight B z).mul (grade_rawPrice φ P z)) (by decide)
  have sub (a : ℝ) : (∫ y, A.weight z y * (rawPrice φ z y - a) ∂A.law z) =
      A.tiltMean φ z - a := by
    simp only [mul_sub]
    rw [integral_sub hp (hw.mul_const a), integral_mul_const,A.unit_weight hL B,one_mul]
    rfl
  refine ⟨?_,?_,fun y => ?_⟩
  · unfold ordinary
    rw [integral_sub hr (integrable_const _),integral_const,probReal_univ,one_smul,sub_self]
  · unfold centered
    rw [sub,sub_self]
  unfold centered ordinary
  rw [sub]
  ring

include hL B H in
theorem squares (z : Inputs d ι) :
    Measurable (A.horizontal φ z) ∧
    Integrable (d.square z.1 z.2.2 (A.horizontal φ z) (A.vertical φ z)) (A.law z) := by
  have ht := Ioc_subset_Icc_self z.1.property
  have ha : 0 < d.localRate z := H.amin_pos.trans_le (H.bounds _ ht z.2.2).1
  have hw := A.grade_weight B z
  have hc := A.grade_centered φ z
  have hg := (A.grade_vertical φ z).1
  have hη := Grade.growth B.factor_growth.2 ht z.2.2
  refine ⟨(measurable_const.mul hw.measurable).sqrt.mul hc.measurable,?_⟩
  have hi := A.integrable_grade hL (z := z) ((hw.const_mul (d.localRate z)).mul hc.sq)
    (by decide)
  have hj := A.integrable_grade hL (z := z) (hη.mul hg.sq) (by decide)
  refine (hi.fun_add hj).congr ?_
  filter_upwards [A.supported z] with y hy
  rw [Data.square,horizontal,mul_pow,Real.sq_sqrt (mul_pos ha (A.weight_pos hL B z hy)).le,
    mul_pow]

end Stage
end
end LSV.Calibration.V5
