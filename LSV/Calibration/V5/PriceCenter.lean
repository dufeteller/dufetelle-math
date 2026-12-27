/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.PriceParts
import LSV.Calibration.V5.WorkIdentity

/-!
# Centered derivative of the tilted price mean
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

def rawSecond (φ : ι → smoothCompactTests) (z : Inputs d ι) (y : ℝ) :=
  trialSum (dx ∘ dx ∘ φ) z y / (z.1:ℝ)^2

theorem grade_rawSecond (P : Potential d) (z : Inputs d ι) :
    Grade P z.1 0 (rawSecond φ z) :=
  (grade_trial (dx ∘ dx ∘ φ) z P).div_const _

theorem price_first (x y : ℝ) :
    testDx (spatial φ v A.scale) (x,y) = rawPrice φ (A.input v x) y := by
  rw [V5.spatial_dx,spatial_apply]
  rfl

theorem price_second (x y : ℝ) :
    testDx (testDx (spatial φ v A.scale)) (x,y) = rawSecond φ (A.input v x) y := by
  have he := testDx_spec (testDx (spatial φ v A.scale)) x y
  simp_rw [V5.spatial_dx] at he
  rw [he.unique (testDx_spec (spatial (dx ∘ φ) v A.scale) x y),V5.spatial_dx,spatial_apply]
  rfl

theorem first_eq (x : ℝ) :
    A.firstMean φ v x = ∫ y, rawPrice φ (A.input v x) y ∂A.law (A.input v x) := by
  simp only [firstMean,A.price_first]

theorem tilted_eq (x : ℝ) :
    A.tiltedDx φ v x = A.tiltMean φ (A.input v x) := by
  simp only [tiltedDx,tiltedMean,tiltMean,A.price_first]

include hL in
theorem mean_centered (x : ℝ) :
    (∫ y, A.centered φ (A.input v x) y ∂A.law (A.input v x)) = -A.shift φ v x := by
  let z := A.input v x
  have hi := A.integrable_grade hL (z := z) (grade_rawPrice φ P z) (by decide)
  rw [shift,tilted_eq,first_eq]
  unfold centered
  rw [integral_sub hi (integrable_const _),integral_const,probReal_univ,one_smul,neg_sub]

def tiltCost (z : Inputs d ι) (D : Directions d) (y : ℝ) :=
  (A.centered φ z y)^2 + D.l (z.1,z.2.2,y) * A.centered φ z y

theorem grade_tiltCost {z : Inputs d ι} (h : B.Good z.1 z.2.2) :
    Grade P z.1 1 (A.tiltCost φ z D) := by
  have ht := Ioc_subset_Icc_self z.1.property
  have hc := A.grade_centered φ z
  exact (hc.sq.mono ht (show 0 + 0 ≤ 1 by decide)).add ((h.derivatives ht).2.2.mul hc)

include hL in
theorem tilted_rate_centered {x : ℝ} (h : B.Good A.t x) :
    let z := A.input v x
    A.tiltedRate φ v D x =
      ∫ y, A.weight z y * (rawSecond φ z y + A.tiltCost φ z D y) ∂A.law z := by
  let z := A.input v x
  let c := A.tiltMean φ z
  let w := A.weight z
  let u := rawPrice φ z
  let a := fun y => D.l (A.t,x,y) + u y
  let b := fun y => a y * u y + rawSecond φ z y
  have ht := Ioc_subset_Icc_self A.ht
  have hw := A.grade_weight B z
  have hu := grade_rawPrice φ P z
  have ha : Grade P A.t 1 a := (h.derivatives ht).2.2.add (hu.mono ht (Nat.zero_le 1))
  have hb : Grade P A.t 1 b := (ha.mul hu).add
    ((grade_rawSecond φ P z).mono ht (Nat.zero_le 1))
  have hi := A.integrable_grade hL (z := z) (hw.mul hb) (by decide)
  have hj := (A.integrable_grade hL (z := z) (hw.mul ha) (by decide)).const_mul c
  have hk := (A.integrable_grade hL (z := z) (hw.mul (A.grade_centered φ z))
    (by decide)).const_mul c
  simp only [tiltedRate,tiltedMean,rawCurvature,Directions.rawSlope,A.tilted_eq,
    A.price_second,A.price_first]
  change (∫ y, w y * b y ∂A.law z) - c * (∫ y, w y * a y ∂A.law z) = _
  have hc := (A.centerings φ hL B z).2.1
  have he : (∫ y, c * (w y * A.centered φ z y) ∂A.law z) = 0 := by
    rw [integral_const_mul,hc,mul_zero]
  have hs : Integrable (fun y => w y * b y - c * (w y * a y)) (A.law z) := hi.sub hj
  rw [← integral_const_mul,← integral_sub hi hj,← sub_zero (∫ y,
    w y * b y - c * (w y * a y) ∂A.law z),← he,← integral_sub hs hk]
  apply integral_congr_ae
  refine ae_of_all _ fun y => ?_
  dsimp only [b,a,u,z,c,w,tiltCost,centered,input]
  ring

end Stage
end
end LSV.Calibration.V5
