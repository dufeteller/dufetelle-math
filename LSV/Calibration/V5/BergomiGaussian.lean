/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.BergomiForward
import Mathlib.Probability.Moments.ComplexMGF

/-!
# Gaussian marginal and expectation of the unleveraged variance at every date
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.V5
noncomputable section

open LSV.Interval (Point Cylinder Profile UpperCut cutoff cutoff_antitone primitive primitive_bounds plateauTest)
open LSV.Interval.Clock (Paths)
open ProbabilityTheory
namespace Bergomi
variable {H : Inputs} {s t x y a b r c l : ℝ}

variable {P : Potential (data H)} {D : Directions (data H)} {A : Target (data H)}
  {B : Bounds P D} {μ : ProbabilityMeasure (ℝ × ℝ)} {Q : ℝ → ProbabilityMeasure ℝ}
  (S : Solution A B μ Q)

variable (hs : ∀ᵐ w ∂(μ : Measure (ℝ × ℝ)), w.2 = 0)
  {s t : Icc (0:ℝ) (data H).T} {E : Set (Paths (data H).T)}


theorem variance_nonneg (H : Inputs) (t : Icc (0:ℝ) (data H).T) : 0 ≤ v H t := by
  have := H.hk
  exact div_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (by linarith) t.2.1))) (by positivity)

theorem frequency_final (H : Inputs) (r t : ℝ) :
    frequency H (r*exp (-H.κ*t)) t = r := by
  rw [frequency,mul_assoc,← exp_add,neg_mul,neg_add_cancel,exp_zero,mul_one]

include hs

theorem signal_mean (a : ℝ) (t : Icc (0:ℝ) (data H).T) :
    (∫ z, signal H a t z ∂S.law.toMeasure) = exp (-(a^2/(4*H.κ))) := by
  have he := signal_event S hs a (s := origin (data H)) (t := t) t.2.1 MeasurableSet.univ
  rw [setIntegral_univ,setIntegral_univ] at he
  have hh : ∀ᵐ z ∂S.law.toMeasure, (z (origin (data H))).2 = 0 := by
    rw [← S.initial] at hs
    exact ae_of_ae_map (ContinuousMap.measurable_eval _).aemeasurable hs
  rw [he]
  refine Eq.trans (integral_congr_ae (g := fun _ => exp (-(a^2/(4*H.κ)))) ?_) (by simp)
  filter_upwards [hh] with z hz
  rw [signal,mode,hz]
  simp [frequency,origin]

theorem input_mean (t : Icc (0:ℝ) (data H).T) :
    (∫ z, input H t z ∂S.law.toMeasure) = H.ξ t := by
  rw [show input H t = fun z => forward H t t (z t).2 from
    funext (fun z => (forward_today H t z).symm)]
  simp_rw [forward_eq]
  rw [integral_const_mul]
  change _*(∫ z, signal H (amplitude H t) t z ∂S.law.toMeasure) = _
  rw [signal_mean S hs,mul_assoc,← exp_add,add_neg_cancel,exp_zero,mul_one]

theorem exp_moment (t : Icc (0:ℝ) (data H).T) (r : ℝ) :
    Integrable (fun z => exp (r*(z t).2)) S.law.toMeasure ∧
    (∫ z, exp (r*(z t).2) ∂S.law.toMeasure) = exp (v H t*r^2/2) := by
  let a := r*exp (-H.κ*t)
  let c := v H t*r^2/2
  have he : (fun z : Paths (data H).T => exp (r*(z t).2)) =
      fun z => exp c * (exp (a^2/(4*H.κ))*signal H a t z) := by
    funext z
    rw [signal,← mode_eq,show frequency H a t = r from frequency_final _ _ _,← exp_add]
    unfold c
    ring_nf
  rw [he,integral_const_mul,integral_const_mul,signal_mean S hs,← exp_add,add_neg_cancel,
    exp_zero,mul_one]
  exact ⟨((signal_int S hs a t).const_mul _).const_mul _,rfl⟩

theorem gaussian (t : Icc (0:ℝ) (data H).T) :
    HasLaw (fun z => (z t).2) (gaussianReal 0 ⟨v H t,variance_nonneg H t⟩) S.law.toMeasure := by
  let Y := fun z : Paths (data H).T => (z t).2
  let N := gaussianReal 0 ⟨v H t,variance_nonneg H t⟩
  have : IsProbabilityMeasure N := instIsProbabilityMeasureGaussianReal 0 ⟨v H t,variance_nonneg H t⟩
  have hm : Measurable Y := (ContinuousMap.measurable_eval t).snd
  have he : mgf Y S.law.toMeasure = mgf id N := by
    refine Eq.trans ?_ (mgf_id_gaussianReal (μ := 0) (v := ⟨v H t,variance_nonneg H t⟩)).symm
    funext r
    simp only [zero_mul,zero_add]
    exact (exp_moment S hs t r).2
  have ha : integrableExpSet Y S.law.toMeasure = univ :=
    eq_univ_of_forall (fun r => (exp_moment S hs t r).1)
  have hc : complexMGF Y S.law.toMeasure = complexMGF id N := by
    funext z
    exact eqOn_complexMGF_of_mgf he (by simp [ha])
  refine ⟨hm.aemeasurable,?_⟩
  simpa only [Measure.map_id] using
    Measure.ext_of_complexMGF_eq hm.aemeasurable aemeasurable_id hc

end Bergomi


end
end LSV.Calibration.V5
