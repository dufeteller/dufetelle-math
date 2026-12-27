/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.PriceGrade

/-!
# Weak derivatives of the variance-weighted numerator and denominator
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


variable {B : Bounds P D} {t : ℝ}

def Data.rawWeight (d : Data) (t : ℝ) (z : smoothCompactTests) (w : ℝ × ℝ) :=
  d.normalized (t,w) * exp (z w)

def Directions.rawSlope (D : Directions d) (t : ℝ) (z : smoothCompactTests)
    (w : ℝ × ℝ) := D.l (t,w) + testDx z w

theorem price_test_section (z : smoothCompactTests) (y : ℝ) :
    SectionDerivative univ (fun x => z (x,y)) (fun x => testDx z (x,y)) :=
  SectionDerivative.smooth_line
    ((z.property.1.comp (contDiff_id.prodMk contDiff_const)).of_le (by simp))
    fun x => testDx_spec z x y

theorem Bounds.PriceTime.weight_section (h : B.PriceTime t) (ht : t ∈ Icc 0 d.T)
    (z : smoothCompactTests) :
    ∀ᵐ y ∂(volume.restrict d.I), SectionDerivative univ
      (fun x => d.rawWeight t z (x,y))
      (fun x => d.rawWeight t z (x,y) * D.rawSlope t z (x,y)) := by
  filter_upwards [h.2,ae_restrict_mem d.isOpen.measurableSet] with y hy hy'
  have hv := hy.exp_of_log (fun x => div_pos (d.V_pos t ht x y hy') (d.scale.positive _))
  have he : SectionDerivative univ (fun x => exp (z (x,y)))
      (fun x => exp (z (x,y)) * testDx z (x,y)) :=
    SectionDerivative.smooth_line
      ((z.property.1.comp (contDiff_id.prodMk contDiff_const)).exp.of_le (by simp))
      (fun x => (testDx_spec z x y).exp)
  refine (hv.mul he).replace EventuallyEq.rfl (ae_of_all _ fun x => ?_)
  dsimp only [Data.rawWeight,Directions.rawSlope]
  ring


namespace Stage
variable (A : Stage P ι) (hL : (P.rate + 4*P.alpha) * d.T^2 ≤ A.L)
  (h : B.PriceTime A.t) (z : smoothCompactTests)

def rawMean (g : ℝ × ℝ → ℝ) (x : ℝ) :=
  ∫ y, d.rawWeight A.t z (x,y) * g (x,y) ∂A.law (A.input 0 0)

def rawMass (x : ℝ) :=
  ∫ y, d.rawWeight A.t z (x,y) ∂A.law (A.input 0 0)

def rawCurvature (D : Directions d) (w : ℝ × ℝ) :=
  D.rawSlope A.t z w * testDx z w + testDx (testDx z) w

include h hL in
theorem raw_sections :
    SectionDerivative univ (A.rawMass z) (A.rawMean z (D.rawSlope A.t z)) ∧
    SectionDerivative univ (A.rawMean z (testDx z).val) (A.rawMean z (A.rawCurvature z D)) := by
  have ht := Ioc_subset_Icc_self A.ht
  have hw : PriceGrade P A.t 1 (d.rawWeight A.t z) :=
    (PriceGrade.variance B ht).mul (PriceGrade.exp_test P A.t z)
  have hz := PriceGrade.test P A.t (testDx z)
  have hl : PriceGrade P A.t 1 (D.rawSlope A.t z) :=
    (PriceGrade.log_slope ht h.1).add (hz.mono ht (Nat.zero_le 1))
  have hc : PriceGrade P A.t 1 (A.rawCurvature z D) :=
    (hl.mul hz).add ((PriceGrade.test P A.t (testDx (testDx z))).mono ht (Nat.zero_le 1))
  have hd := (A.law_ac (A.input 0 0)).ae_le (h.weight_section ht z)
  refine ⟨(hw.bound (A := A) hL (by decide)).derivative
    ((hw.mul hl).bound (A := A) hL (by decide)) hd,?_⟩
  apply ((hw.mul hz).bound (A := A) hL (by decide)).derivative
    ((hw.mul hc).bound (A := A) hL (by decide))
  filter_upwards [hd] with y hy
  refine (hy.mul (price_test_section (testDx z) y)).replace EventuallyEq.rfl
    (ae_of_all _ fun x => ?_)
  dsimp only [rawCurvature]
  ring

end Stage
end
end LSV.Calibration.V5
