/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.Correlation
import LSV.Calibration.CIR.TimePrice

/-!
# The weak derivative of the correlated price flux
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open LSV.Interval (PriceDensity SectionDerivative)
namespace Market
variable (D : Market) {Q : ℝ → ProbabilityMeasure ℝ} (q : PriceDensity D.T Q)
  {K : ℝ≥0} {s : ℝ}

def mixedSlope (s x : ℝ) :=
  deriv (D.mixedPrice s) x + D.mixedPrice s x*q.score (s,x)

theorem mixedSlope_measurable (s : ℝ) : Measurable (D.mixedSlope q s) :=
  (measurable_deriv _).add (((D.measurable.comp
    (measurable_const.prodMk measurable_id)).mul
      ((D.H.measurable.comp (measurable_const.prodMk measurable_id)).sqrt)).mul
        (q.score_measurable.comp (measurable_const.prodMk measurable_id)))

theorem mixedSlope_section (h : D.Spatial K) (hs : s ∈ Ioc 0 D.T)
    (hq : SectionDerivative univ (fun x => q.q (s,x)) (fun x => q.q (s,x)*q.score (s,x))) :
    SectionDerivative univ (fun x => q.q (s,x)*D.mixedPrice s x)
      (fun x => q.q (s,x)*D.mixedSlope q s x) := by
  refine (hq.mul (D.mixedPrice_section h (Ioc_subset_Icc_self hs))).replace
    EventuallyEq.rfl (ae_of_all _ fun x => ?_)
  unfold mixedSlope
  ring

def slopeCost (K : ℝ≥0) := 2*((D.mixedLip K:ℝ)^2 + (√D.H.hi)^2)

theorem slopeCost_nonneg (K : ℝ≥0) : 0 ≤ D.slopeCost K := by unfold slopeCost; positivity

theorem mixedSlope_bound (h : D.Spatial K) (hs : s ∈ Icc 0 D.T) (x : ℝ) :
    (D.mixedSlope q s x)^2 ≤ D.slopeCost K*(1+q.score (s,x)^2) := by
  have h₁ : |deriv (D.mixedPrice s) x| ≤ (D.mixedLip K:ℝ) :=
    norm_deriv_le_of_lipschitz (D.mixedPrice_lipschitz h hs)
  have h₂ := sq_le_sq.mpr ((D.mixedPrice_bound hs x).trans (le_abs_self _))
  have h₃ := sq_le_sq.mpr (h₁.trans (le_abs_self _))
  unfold mixedSlope slopeCost
  linarith only [sq_nonneg (deriv (D.mixedPrice s) x - D.mixedPrice s x*q.score (s,x)),
    h₃,mul_le_mul_of_nonneg_right h₂ (sq_nonneg (q.score (s,x))),
    sq_nonneg (√D.H.hi),sq_nonneg ((D.mixedLip K:ℝ)*q.score (s,x))]

theorem mixedSlope_integrable (h : D.Spatial K) (hs : s ∈ Ioc 0 D.T)
    (hi : Integrable (fun x => q.score (s,x)^2) (Q s : Measure ℝ)) :
    Integrable (D.mixedSlope q s) (Q s : Measure ℝ) := by
  have hu := ((integrable_const 1).fun_add hi).const_mul (D.slopeCost K)
  refine ((integrable_const 1).fun_add hu).mono'
    (D.mixedSlope_measurable q s).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs]
  nlinarith only [D.mixedSlope_bound q h (Ioc_subset_Icc_self hs) x,
    sq_nonneg (|D.mixedSlope q s x|-1),sq_abs (D.mixedSlope q s x),abs_nonneg (D.mixedSlope q s x)]

end Market

end
end LSV.Calibration.CIR
