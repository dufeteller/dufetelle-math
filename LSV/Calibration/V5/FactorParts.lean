/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.GoodSections
import LSV.Calibration.V5.Horizontal

/-!
# The two factor integrations by parts in (45)

Use the whole diffusion coefficient, including the volatility in the
cross term. No derivative of the tilt mean enters.
-/

open MeasureTheory Set Real
open LSV.Interval (Point SectionDerivative)
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace LSV.Calibration.V5
noncomputable section

variable {d : Data} {P : Potential d} {D : Directions d} {ι : Type} [Fintype ι]


def cross (d : Data) (t x y : ℝ) :=
  d.rho (t,x,y) * d.eta (t,x,y) * √(d.normalized (t,x,y))

theorem Bounds.grade_cross (B : Bounds P D) {t : ℝ} (ht : t ∈ Icc 0 d.T) (x : ℝ) :
    Grade P t 1 (cross d t x) := by
  convert Grade.growth (Growth.mixed B) ht x using 1
  funext y
  unfold cross
  ring

namespace Stage
variable (A : Stage P ι) (φ : ι → smoothCompactTests)
  (hφ : A.test = fun i => boundedTest (φ i))
  (hL : (P.rate + 4*P.alpha) * d.T^2 ≤ A.L)
  (B : Bounds P D) (H : Target d)

include hL hφ

theorem weighted_parts {z : Inputs d ι} {a b v w : ℝ → ℝ}
    (ha : Grade P z.1 1 a) (hb : Grade P z.1 1 b)
    (hv : Grade P z.1 1 v) (hw : Grade P z.1 1 w)
    (ha' : SectionDerivative d.I a b) (hv' : SectionDerivative d.I v w) :
    (∫ y, a y * w y ∂A.law z) =
      -(∫ y, (b y + A.vertical φ z y * a y) * v y ∂A.law z) := by
  have hg := (A.grade_vertical φ z).1
  have he := A.parts hL (A.density_section φ hφ z) hg (ha.mul hv)
    ((hb.mul hv).add (ha.mul hw)) (by decide) (by decide) (ha'.mul hv')
  have hi := A.integrable_grade hL (z := z) (hb.mul hv) (by decide)
  have hj := A.integrable_grade hL (z := z) (ha.mul hw) (by decide)
  have hk := A.integrable_grade hL (z := z) (hg.mul (ha.mul hv)) (by decide)
  rw [integral_add hi hj] at he
  simp only [add_mul,mul_assoc]
  rw [integral_add hi hk]
  linarith

variable {B : Bounds P D} {z : Inputs d ι} (h : B.Good z.1 z.2.2)
include h

theorem diagonal_parts :
    (∫ y, d.eta (z.1,z.2.2,y)^2 * A.verticalSlope φ z y ∂A.law z) =
      -(∫ y, (D.aY (z.1,z.2.2,y) + A.vertical φ z y * d.eta (z.1,z.2.2,y)^2) *
        A.vertical φ z y ∂A.law z) := by
  have ht := Ioc_subset_Icc_self z.1.property
  exact A.weighted_parts φ hφ hL (z := z) (Grade.growth B.factor_growth.2 ht _)
    (h.derivatives ht).1 (A.grade_vertical φ z).1 (A.grade_vertical φ z).2 h.1
    (A.vertical_section φ z)

def rawMixed (φ : ι → smoothCompactTests) (z : Inputs d ι) (y : ℝ) :=
  trialSum (dy ∘ dx ∘ φ) z y / (z.1:ℝ)^2

omit h hL hφ in
theorem grade_rawMixed (P : Potential d) (z : Inputs d ι) :
    Grade P z.1 0 (rawMixed φ z) :=
  (grade_trial (dy ∘ dx ∘ φ) z P).div_const _

omit h hL hφ in
theorem centered_section (z : Inputs d ι) :
    SectionDerivative d.I (A.centered φ z) (rawMixed φ z) :=
  d.section_C1 (fun y _ => ((dy_trial (dx ∘ φ) z y).div_const _).sub_const _)
    (fun y _ => ((dy_trial (dy ∘ dx ∘ φ) z y).div_const _).continuousAt.continuousWithinAt)

theorem mixed_parts :
    (∫ y, cross d z.1 z.2.2 y * rawMixed φ z y ∂A.law z) =
    -(∫ y, (D.kY (z.1,z.2.2,y) + A.vertical φ z y * cross d z.1 z.2.2 y) *
      A.centered φ z y ∂A.law z) := by
  have ht := Ioc_subset_Icc_self z.1.property
  exact A.weighted_parts φ hφ hL (z := z) (B.grade_cross ht _)
    (h.derivatives ht).2.1 ((A.grade_centered φ z).mono ht (Nat.zero_le 1))
    ((grade_rawMixed φ P z).mono ht (Nat.zero_le 1)) h.2.1 (A.centered_section φ z)

end Stage
end
end LSV.Calibration.V5
