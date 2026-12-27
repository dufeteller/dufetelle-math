/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.CrossingOrder
import LSV.Calibration.CIR.MomentTelescope
import LSV.Calibration.CIR.GainCost

/-!
# The two estimates on the measure of the crossingSet region in (62)
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5.Parabolic (Field)
open CIR.Dynamic (Budget)
open Sequence.Limit (WeakSolution)
open LSV.Interval (Cylinder Model)
namespace Quadratic.Construction
variable {D : Market} {P : Parameters} {μ : ProbabilityMeasure (ℝ × ℝ)} {m : ℕ}
  {reg : Regime} (U : Construction D P μ m reg) {z : ℝ × ℝ} {K p : ℝ}

open LSV.Interval (SectionDerivative)
open Sequence.Limit (expense)

open Flux (radius radius_pos radius_le radius_limit)
variable {b H B : ℝ} {k : ℝ≥0}

open Truncated (Orders)
variable (R : Orders P.ν b) {j : ℕ}

variable (n i : ℕ)


def crossingSet (n i : ℕ) : Set (ℝ × ℝ) :=
  {z | R.Cross n i (fun j => U.layer j z)}

theorem crossing_meas : MeasurableSet (U.crossingSet R n i) := by
  by_cases hn : n < i
  · have he : U.crossingSet R n i =
        {z | R.height * U.layer n z ≤ radius i^R.α * U.layer i z} ∩
        ⋂ j ∈ Ico n i, {z | radius j^R.α * U.layer j z ≤ 2*R.height*U.layer n z} := by
      ext z
      simp only [crossingSet,Truncated.Orders.Cross,mem_ofPred_eq,hn,true_and,mem_inter_iff,
        mem_iInter,mem_Ico,and_imp]
    rw [he]
    exact (measurableSet_le (measurable_const.mul (U.layer_meas _))
      (measurable_const.mul (U.layer_meas _))).inter (MeasurableSet.biInter
        (Set.to_countable _) fun j _ => measurableSet_le
          (measurable_const.mul (U.layer_meas _)) (measurable_const.mul (U.layer_meas _)))
  have he : U.crossingSet R n i = ∅ := by ext; simp [crossingSet,Truncated.Orders.Cross,hn]
  rw [he]
  exact MeasurableSet.empty

theorem crossing_bounds (hz : U.Values z) (he : z ∈ U.crossingSet R n i) :
    U.layer n z ≤ radius i^R.α * U.layer i z ∧
    1 ≤ R.mark*radius i*U.I z ∧ 1 ≤ 2*U.smallMass (R.windowSize*radius i) z := by
  obtain ⟨Q,_,hI,hL,hU⟩ := hz.profile
  have hh : R.Cross n i (SmoothCut.L Q) := by
    rw [show SmoothCut.L Q = fun j => U.layer j z from funext hL]
    exact he
  have hu := R.crossing_mass hh
  have hl := R.contrast hh
  rw [hL,hL] at hl
  rw [hU,hI] at hu
  refine ⟨hl,hu.1,hu.2.trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 2)
  have hs : SmoothCut.window (i-R.gap) ⊆ Iio (R.windowSize*radius i) := by
    have hn := (Nat.zero_le n |>.trans_lt (R.comparison hh).1).ne'
    rw [R.window_eq hh,SmoothCut.window,ite_eq_right hn]
    exact Iic_subset_Iio.mpr (by linarith [radius_pos (i-R.gap)])
  apply integral_mono (hz.fibre.density.indicator (SmoothCut.window_meas _))
    (hz.fibre.density.indicator measurableSet_Iio)
  intro y
  by_cases h : y ∈ SmoothCut.window (i-R.gap)
  · rw [indicator_of_mem h,indicator_of_mem (hs h)]
  rw [indicator_of_notMem h]
  exact indicator_nonneg (fun _ _ => hz.fibre.nonnegative _) _

theorem estimate_sixty_two (hm : P.ν ≤ m) :
    U.law.real (U.crossingSet R n i) ≤ R.mark*radius i*U.N ∧
    U.law.real (U.crossingSet R n i) ≤
      2*(D.T*ballConstant P D.T m*R.windowSize^P.ν)*radius i^P.ν := by
  have hr := radius_pos i
  have ht := R.mark_pos
  have hw := R.windowSize_pos
  have hv := U.crossing_meas R n i
  have hi := U.one_budget.integrable.indicator hv
  have hu := U.energy_budget.2.scale (show 0 ≤ R.mark*radius i by positivity)
  have hh := (U.window_budget hm (mul_pos hw hr)).scale two_pos.le
  rw [← setIntegral_one_eq_measureReal,← integral_indicator hv]
  constructor
  · refine (integral_mono_ae hi hu.integrable ?_).trans hu.upper
    filter_upwards [U.paid_values] with z hz
    by_cases h : z ∈ U.crossingSet R n i
    · rw [indicator_of_mem h]
      exact (U.crossing_bounds R n i hz h).2.1
    rw [indicator_of_notMem h]
    exact mul_nonneg (by positivity) (U.energy.row_positive _ _)
  refine (integral_mono_ae hi hh.integrable ?_).trans (hh.upper.trans_eq ?_)
  · filter_upwards [U.paid_values] with z hz
    by_cases h : z ∈ U.crossingSet R n i
    · rw [indicator_of_mem h]
      exact (U.crossing_bounds R n i hz h).2.2
    rw [indicator_of_notMem h]
    exact mul_nonneg two_pos.le (U.smallMass_bounds _ hz.fibre).1
  rw [mul_rpow hw.le hr.le]
  ring
end Quadratic.Construction
end
end LSV.Calibration.CIR
