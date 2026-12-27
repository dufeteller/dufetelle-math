/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.InteriorChange

/-!
# Absolute continuity in time for each test in the joint equation
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

namespace FirstMoment
open Transition (largePart remainder)
variable {D : Market} {P : Parameters} {μ : ProbabilityMeasure (ℝ × ℝ)}
  {b C s t r : ℝ} {n : ℕ}

open LSV.Interval.Clock (Paths)
open Sequence.Limit.WeakSolution (scale scales firstBudget)

open ProbabilityTheory
open LSV.Interval (Cylinder Model cylinderPoint measurable_cylinderPoint)

open Compensation (Site)
open Rigidity (Admissible)
open Young (R S draw sizeBiased)
open V5 (dx dy)
open LSV.Interval (point Point measurable_point)
open FirstMoment.Projection (v mixed timesId multiplier)

namespace Young
variable {F : ∀ n, Step D P μ n} (L : Young F)
  (hi : Integrable Prod.snd (μ : Measure (ℝ × ℝ)))

open InteriorDensity (Cell slab target)

open V5.Tests (value)
open Compensation (times)
open scoped ContDiff


def response (φ : smoothCompactTests) (t : ℝ) :=
  ∫ b, L.action hi φ ((t,b.1),b.2) ∂(L.law t : Measure Cell)

theorem action_dates (φ : smoothCompactTests) :
    Integrable (fun p : Point => L.action hi φ (cylinderPoint p)) L.occupation := by
  rw [L.occupation_eq]
  exact (integrable_map_measure (L.action_meas hi φ).aestronglyMeasurable
    measurable_cylinderPoint.aemeasurable).mp (L.action_int hi φ)

theorem regular_dates (φ : smoothCompactTests) :
    AbsolutelyContinuousOnInterval (fun t => t*value φ (L.law t)) 0 D.T ∧
      ∀ᵐ t ∂times D.T, deriv (fun s => s*value φ (L.law s)) t =
        value φ (L.law t) + t*L.response hi φ t := by
  have hh := L.action_dates hi φ
  rw [L.occupation_eq] at hh
  have hg : IntegrableOn (L.response hi φ) (Icc 0 D.T) := hh.integral_compProd
  have he (t : ℝ) (ht : t ∈ Icc 0 D.T) :
      value φ (L.law t) - value φ (L.law 0) = ∫ s in Ioc 0 t, L.response hi φ s := by
    rw [L.time_balance hi φ ht,L.time_balance hi φ (left_mem_Icc.mpr D.pos.le),
      Ioc_self,Measure.restrict_empty,integral_zero_measure,add_zero,add_sub_cancel_left]
    rfl
  obtain ⟨hc,hd⟩ := LSV.Interval.integral_balance_regular D.pos.le hg he
  have ha : ContDiff ℝ 1 (fun t : ℝ => t) := contDiff_id
  refine ⟨ha.contDiffOn.absolutelyContinuousOnInterval.fun_mul hc,?_⟩
  rw [times,Measure.restrict_congr_set Ioc_ae_eq_Icc]
  filter_upwards [hd] with t ht
  rw [((hasDerivAt_id' t).fun_mul ht).deriv,one_mul]


end Young

end FirstMoment

end
end LSV.Calibration.CIR
