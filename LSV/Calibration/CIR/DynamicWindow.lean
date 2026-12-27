/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.DynamicBall

/-!
# Identifying conditional boundary mass through the joint slices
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
open SmoothCut (θ C window)
variable (n : ℕ)

variable {s t : ℝ}


theorem slice_ball (s : ℝ) :
    ∀ᵐ t ∂Fisher.times D.T, (∫ x, U.smallMass s (t,x) ∂(U.F.Z.Q t : Measure ℝ)) =
      ((U.h.ν t : Measure (ℝ × ℝ)).map Prod.snd).real (Iio s) := by
  have he : (D.model P).clock = Fisher.times D.T := (Measure.restrict_congr_set Ioc_ae_eq_Icc).symm
  have hh := U.h.slices
  have hi := (D.model P).slice_integrable U.h.density.1
  rw [he] at hh hi
  filter_upwards [hh,hi,U.paid_rows (U.smallMass_int s),ae_restrict_mem measurableSet_Ioc]
    with t ht ht₁ ht₂ ht₃
  let A : Set (ℝ × ℝ) := Prod.snd ⁻¹' Iio s
  have hA : MeasurableSet A := measurable_snd measurableSet_Iio
  have hp := Model.slice_measurable U.h.measurable t
  have hn (z) : 0 ≤ Model.slice U.h.p t z := U.h.nonnegative _
  have hx : ((U.h.ν t : Measure (ℝ × ℝ)).map Prod.snd).real (Iio s) =
      ∫ z, A.indicator (Model.slice U.h.p t) z ∂(D.model P).plane := by
    rw [measureReal_def,Measure.map_apply measurable_snd measurableSet_Iio,← measureReal_def]
    change (U.h.ν t : Measure (ℝ × ℝ)).real A = _
    rw [← setIntegral_one_eq_measureReal,← integral_indicator hA,ht,Model.sliceLaw,
      integral_withDensity_ofReal _ _ hp.aemeasurable (ae_of_all _ hn)]
    apply integral_congr_ae
    refine ae_of_all _ fun z => ?_
    by_cases hz : z ∈ A <;> simp [hz]
  rw [← (Score.density_integral U.F.q ht₃ ht₂).2,hx,integral_prod _ (ht₁.indicator hA)]
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  dsimp only [smallMass]
  rw [← integral_const_mul]
  apply integral_congr_ae
  refine ae_of_all _ fun y => ?_
  by_cases hy : y < s
  · simp only [A,indicator_of_mem (show (x,y) ∈ Prod.snd ⁻¹' Iio s from hy),
      indicator_of_mem (show y ∈ Iio s from hy),Sequence.Limit.conditional,Model.slice]
    exact mul_div_cancel₀ _ (U.F.q.positive _ ht₃ _).ne'
  simp [A,hy]

theorem window_budget (hm : P.ν ≤ m) (hs : 0 < s) :
    Budget U.law (U.smallMass s) (D.T*ballConstant P D.T m * s^P.ν) := by
  have hi := U.smallMass_int s
  refine ⟨hi,?_⟩
  have hj := (U.F.price_integral ((U.F.paid_transfer _).1.mp hi)).1
  simp only [integral_const_mul] at hj
  rw [U.paid_integral hi]
  have he : (∫ _ in Ioc (0:ℝ) D.T, ballConstant P D.T m * s^P.ν) =
      D.T*ballConstant P D.T m * s^P.ν := by
    rw [setIntegral_const,Real.volume_real_Ioc_of_le D.pos.le,sub_zero,smul_eq_mul,mul_assoc]
  refine (integral_mono_ae hj (integrable_const _) ?_).trans_eq he
  filter_upwards [U.slice_ball s,ae_restrict_mem measurableSet_Ioc] with t ht ht'
  rw [ht]
  exact U.small_ball hm ht' hs

end Quadratic.Construction
end
end LSV.Calibration.CIR
