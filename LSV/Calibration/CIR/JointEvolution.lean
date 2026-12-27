/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.JointAction

/-!
# The limiting nonlinear Fokker–Planck equation before recovery of a density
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


open V5.Tests (value)

def through (t : ℝ) := {w : Cylinder | w.1.1 ∈ Ioc 0 t}
theorem through_meas (t : ℝ) : MeasurableSet (through t) :=
  measurable_fst (measurable_fst measurableSet_Ioc)

theorem integrated_action (φ : smoothCompactTests) (t : ℝ) :
    (∫ w in through t, L.action hi φ w ∂L.spaceTime) =
      ∫ z in Step.slab t, Joint.generator D P φ z (L.point hi z) ∂base D P μ := by
  have ha := (L.action_int hi φ).indicator (through_meas t)
  rw [← L.barycentre_eq] at ha
  rw [← integral_indicator (through_meas t),← L.barycentre_eq,Measure.integral_compProd ha,
    ← integral_indicator (show MeasurableSet (Step.slab t) from measurable_fst measurableSet_Ioc)]
  refine integral_congr_ae ?_
  filter_upwards [L.conditional_action hi φ] with z hz
  by_cases h : z.1 ∈ Ioc 0 t
  · simpa only [indicator,through,Step.slab,mem_ofPred_eq,h,ite_true] using hz
  simp only [indicator,through,Step.slab,mem_ofPred_eq,h,ite_false,integral_const,smul_zero]

theorem evolution (φ : smoothCompactTests) (ht : t ∈ Icc 0 D.T) :
    value φ (L.law t) = value φ μ + ∫ w in through t, L.action hi φ w ∂L.spaceTime := by
  rw [L.integrated_action hi φ t]
  exact L.joint_balance hi φ ht

theorem time_balance (φ : smoothCompactTests) (ht : t ∈ Icc 0 D.T) :
    value φ (L.law t) = value φ μ +
      ∫ s in Ioc 0 t, ∫ w, L.action hi φ ((s,w.1),w.2) ∂(L.law s : Measure (ℝ × ℝ)) := by
  rw [L.evolution hi φ ht,← integral_indicator (through_meas t),
    L.time_test ((L.action_meas hi φ).indicator (through_meas t))
      ((L.action_int hi φ).indicator (through_meas t))]
  congr 1
  have he (s : ℝ) : (∫ w, (through t).indicator (L.action hi φ) ((s,w.1),w.2)
      ∂(L.law s : Measure (ℝ × ℝ))) = (Ioc 0 t).indicator (fun r =>
      ∫ w, L.action hi φ ((r,w.1),w.2) ∂(L.law r : Measure (ℝ × ℝ))) s := by
    by_cases h : s ∈ Ioc 0 t <;> simp only [indicator,through,mem_ofPred_eq,h,ite_true,ite_false,integral_const,smul_zero]
  simp_rw [he]
  rw [integral_indicator measurableSet_Ioc,show (D.model P).clock = Compensation.times D.T from
    (Measure.restrict_congr_set Ioc_ae_eq_Icc).symm,Compensation.times,
    Measure.restrict_restrict measurableSet_Ioc,inter_eq_left.mpr (Ioc_subset_Ioc_right ht.2)]

end Young

end FirstMoment

end
end LSV.Calibration.CIR
