/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.ReferenceDefect

/-!
# Price commutators controlled by the weak second derivative
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5.Parabolic (Field Bdd)
open scoped ContDiff
namespace Fisher
variable {T ε κ : ℝ}

open ProbabilityTheory
open V5 (averageLaw)
open LSV.Interval (PriceDensity SectionDerivative)
variable {d : V5.Data} {Q : ℝ → ProbabilityMeasure ℝ} {k : ℝ → ℝ} {f g : Field}

variable {δ : ℝ}

variable (H : V5.Target d) (q : PriceDensity d.T Q) (hQ : V5.PriceEquation d.a d.T Q)

open V5 (mesh mesh_pos mesh_limit weighted weighted_bdd weighted_dx weighted_eq)


variable {q} {t K : ℝ} {u : ℝ → ℝ}

theorem Section.curvature_bound (h : Section d q t) (hu : Slope d t H.K K u)
    (hδ : 0 < δ) (x : ℝ) :
    |d.a (t,x)*second Q δ (t,x) - 2*rate H Q δ (t,x)| ≤ allowance H K*large δ q (t,x) := by
  let c := d.a (t,x)+u x
  have ht := Ioc_subset_Icc_self h.good.1
  have hab : |d.a (t,x)| ≤ |H.amax| := by
    rw [abs_of_pos (H.amin_pos.trans_le (H.bounds t ht x).1)]
    exact (H.bounds t ht x).2.trans (le_abs_self _)
  have hc : |c| ≤ allowance H K := by
    unfold c allowance
    linarith [(abs_add_le (d.a (t,x)) (u x)),hu.bound x,le_abs_self H.K,abs_nonneg K]
  have ha := allowance_pos H K
  have hh : (Q t : Measure ℝ) ≪ volume := by
    rw [← q.law t h.good.1]
    exact withDensity_absolutelyContinuous _ _
  rw [Section.curvature H h hδ x c]
  apply h.large_bound hδ x
  filter_upwards [hh.ae_le hu.agrees] with y hy
  constructor
  · rw [abs_mul,abs_neg]
    exact mul_le_mul hc (le_add_of_nonneg_left zero_le_one) (abs_nonneg _) ha.le
  rw [Score.J,← hy,show d.a (t,x)*q.score (t,y) -
      (u y + d.a (t,y) + d.a (t,y)*q.score (t,y)) + c =
      (d.a (t,x)-d.a (t,y))*(1+q.score (t,y)) + (u x-u y) by unfold c; ring]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul]
  have hf : |1+q.score (t,y)| ≤ size q (t,y) := by simpa [size] using abs_add_le 1 (q.score (t,y))
  have hl := (H.lip t ht x y).trans
    (mul_le_mul_of_nonneg_right (le_abs_self H.K) (abs_nonneg _))
  have hg := mul_le_mul hl hf (abs_nonneg _) (by positivity)
  have hx := (hu.lip x y).trans (mul_le_mul_of_nonneg_right (le_abs_self K) (abs_nonneg _))
  refine (add_le_add hg hx).trans ?_
  unfold allowance size at *
  nlinarith only [abs_nonneg (x-y),mul_nonneg (abs_nonneg (x-y)) (abs_nonneg (q.score (t,y))),
    mul_nonneg (abs_nonneg K) (mul_nonneg (abs_nonneg (x-y)) (abs_nonneg (q.score (t,y)))),
    mul_nonneg (abs_nonneg H.amax) (mul_nonneg (abs_nonneg (x-y))
      (add_nonneg zero_le_one (abs_nonneg (q.score (t,y)))))]

end Fisher

end
end LSV.Calibration.CIR
