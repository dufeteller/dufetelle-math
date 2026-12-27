/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.PriceWeight

/-!
# Price derivative of the unnormalised tilt

We work with one fixed reference law on the factor. The product
of the variance and the exponential has logarithmic slope l + z_x.
The two projections use the same reference and exceptional times.
-/

open MeasureTheory Set Real Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

variable {d : Model} {P : Potential d} {D : Directions d} {B : Bounds P D} {t : ℝ}

def Bounds.PriceTime (B : Bounds P D) (t : ℝ) :=
  (∀ᵐ x ∂volume, B.Good t x) ∧
  ∀ᵐ y ∂d.factor, SectionDerivative univ
    (fun x => log (d.V (t,x,y))) (fun x => D.l (t,x,y))

theorem Bounds.price_times (B : Bounds P D) :
    ∀ᵐ t ∂d.clock, B.PriceTime t := B.good_sections.and D.logV

def Directions.rawSlope (D : Directions d) (t : ℝ) (z : smoothCompactTests)
    (w : ℝ × ℝ) := D.l (t,w) + testDx z w

theorem price_test_section (z : smoothCompactTests) (y : ℝ) :
    SectionDerivative univ (fun x => z (x,y)) (fun x => testDx z (x,y)) :=
  SectionDerivative.smooth_line
    ((z.property.1.comp (contDiff_id.prodMk contDiff_const)).of_le (by simp))
    fun x => testDx_spec z x y

theorem Bounds.PriceTime.weight_section (h : B.PriceTime t) (ht : t ∈ Icc 0 d.T)
    (z : smoothCompactTests) :
    ∀ᵐ y ∂d.factor, SectionDerivative univ
      (fun x => d.rawWeight t z (x,y))
      (fun x => d.rawWeight t z (x,y) * D.rawSlope t z (x,y)) := by
  filter_upwards [h.2,d.ae_factor] with y hy hy'
  have hv := hy.exp_of_log (fun x => d.V_pos t ht x y hy')
  have he : SectionDerivative univ (fun x => exp (z (x,y)))
      (fun x => exp (z (x,y)) * testDx z (x,y)) :=
    SectionDerivative.smooth_line
      ((z.property.1.comp (contDiff_id.prodMk contDiff_const)).exp.of_le (by simp))
      (fun x => (testDx_spec z x y).exp)
  refine (hv.mul he).replace EventuallyEq.rfl (ae_of_all _ fun x => ?_)
  dsimp only [Model.rawWeight,Directions.rawSlope]
  ring

namespace Fibre
variable (m : Fibre P) (h : B.PriceTime m.t) (z : smoothCompactTests)

def rawMean (g : ℝ × ℝ → ℝ) (x : ℝ) :=
  ∫ y, d.rawWeight m.t z (x,y) * g (x,y) ∂m.law

def rawMass (x : ℝ) := ∫ y, d.rawWeight m.t z (x,y) ∂m.law

def rawCurvature (D : Directions d) (w : ℝ × ℝ) :=
  D.rawSlope m.t z w * testDx z w + testDx (testDx z) w

include h in
theorem raw_sections :
    SectionDerivative univ (m.rawMass z) (m.rawMean z (D.rawSlope m.t z)) ∧
    SectionDerivative univ (m.rawMean z (testDx z).val) (m.rawMean z (m.rawCurvature z D)) := by
  have hw : P.PriceSlow m.t (d.rawWeight m.t z) :=
    (Potential.PriceSlow.variance B m.ht).mul (Potential.PriceSlow.exp_test P m.ht z)
  have hz := Potential.PriceSlow.test P m.ht (testDx z)
  have hl : P.PriceSlow m.t (D.rawSlope m.t z) :=
    (Potential.PriceSlow.log_slope m.ht h.1).add hz
  have hc : P.PriceSlow m.t (m.rawCurvature z D) :=
    (hl.mul hz).add (Potential.PriceSlow.test P m.ht (testDx (testDx z)))
  have hd := m.ac.ae_le (h.weight_section m.ht z)
  refine ⟨(hw.bound m).derivative ((hw.mul hl).bound m) hd,?_⟩
  apply ((hw.mul hz).bound m).derivative ((hw.mul hc).bound m)
  filter_upwards [hd] with y hy
  refine (hy.mul (price_test_section (testDx z) y)).replace EventuallyEq.rfl
    (ae_of_all _ fun x => ?_)
  dsimp only [rawCurvature]
  ring

include h in
theorem raw_quotient :
    SectionDerivative univ
      (fun x => m.rawMean z (testDx z).val x / m.rawMass z x)
      (fun x => (m.rawMean z (m.rawCurvature z D) x * m.rawMass z x -
        m.rawMean z (testDx z).val x * m.rawMean z (D.rawSlope m.t z) x) /
        m.rawMass z x ^ 2) := by
  obtain ⟨c,hc,hl⟩ := m.rawWeight_lower B z
  obtain ⟨hd,hn⟩ := m.raw_sections h z
  exact hn.div hd hc hl

end Fibre
end
end LSV.Interval
