/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.PriceCenter
import LSV.Calibration.V5.LogSlope
import LSV.Autonomous.FibreLog

/-!
# The derivative of the logarithmic normalized mean at finite rank
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
open LSV.Interval (Point SectionDerivative)
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace LSV.Calibration.V5
noncomputable section

variable {d : Data} {P : Potential d} {D : Directions d} {ι : Type} [Fintype ι]

open LSV.Interval (testDx projectTest_smooth)
open scoped ContDiff
namespace Stage
variable (A : Stage P ι) (φ : ι → smoothCompactTests)
  (hφ : A.test = fun i => boundedTest (φ i))
  (v : ι → ℝ)
  (hL : (P.rate + 4*P.alpha) * d.T^2 ≤ A.L)
  {B : Bounds P D}

def logMean (x : ℝ) := log (A.mean d.normalized (A.input v x))

def logSlope (D : Directions d) (x : ℝ) :=
  A.tiltedMean v (D.rawSlope A.t (spatial φ v A.scale)) x - A.firstMean φ v x

include hφ hL in
theorem log_section (h : B.PriceTime A.t) :
    SectionDerivative univ (A.logMean v) (A.logSlope φ v D) := by
  let z := spatial φ v A.scale
  obtain ⟨c,hc,hl⟩ := A.raw_mass_lower φ hφ v hL B
  have hraw := (A.raw_sections hL h z).1.log_of_lower hc hl
  have hnorm : SectionDerivative univ (fun x => log (A.relativePartition v x))
      (A.firstMean φ v) := by
    have hc : ContDiff ℝ 1 (A.relativePartition v) := by
      rw [show A.relativePartition v = _ from funext (A.relative_formula φ hφ v)]
      exact ((projectTest_smooth _ _).add contDiff_const).of_le (by simp)
    apply SectionDerivative.smooth_line (hc.log (fun x => (A.relative_positive v x).ne'))
    intro x
    have ht := (A.relative_dx φ hφ v x).log (A.relative_positive v x).ne'
    rwa [mul_div_cancel_left₀ _ (A.relative_positive v x).ne'] at ht
  apply (hraw.sub hnorm).replace
  · refine ae_of_all _ fun x => ?_
    have hp : 0 < A.mean d.normalized (A.input v x) := A.denominator_pos hL B _
    dsimp only
    rw [show A.rawMass z x = _ from A.raw_mass_eq φ hφ v x,
      log_mul (A.relative_positive v x).ne' hp.ne',add_sub_cancel_left]
    rfl
  · refine ae_of_all _ fun x => ?_
    dsimp only
    rw [show A.rawMean z (D.rawSlope A.t z) x = _ from
      A.raw_mean_eq φ hφ v hL B (D.rawSlope A.t z) x,
      mul_div_cancel_left₀ _ (show A.rawMass (spatial φ v A.scale) x ≠ 0 from (hc.trans_le (hl x)).ne')]
    rfl

include hL in
theorem logSlope_eq {x : ℝ} (h : B.Good A.t x) :
    let z := A.input v x
    A.logSlope φ v D x =
    (∫ y, A.weight z y * D.l (A.t,x,y) ∂A.law z) -
      ∫ y, A.centered φ z y ∂A.law z := by
  let z := A.input v x
  have hw := A.grade_weight B z
  have ht := Ioc_subset_Icc_self A.ht
  have hi := A.integrable_grade hL (z := z) (hw.mul (h.derivatives ht).2.2) (by decide)
  have hj := A.integrable_grade hL (z := z) (hw.mul (grade_rawPrice φ P z)) (by decide)
  dsimp only
  rw [A.mean_centered φ v hL,sub_neg_eq_add,shift,A.tilted_eq]
  simp only [logSlope,tiltedMean,Directions.rawSlope,A.price_first,mul_add]
  rw [integral_add hi hj,add_sub_assoc]
  rfl

end Stage
end
end LSV.Calibration.V5
