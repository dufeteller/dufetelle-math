/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.LoadingDates
import LSV.Calibration.CIR.LoadingUniform

/-!
# Reciprocal powers under the calibrated path law
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5.CIRLoading (data index variance)
open LSV.Interval.Clock
open V5.Solution (observe)
open LSV.Interval (Cylinder Model Point Balance DominatedLimit ColumnLimit testDx testDy testDx_spec testDy_spec)
open FactorProbe HestonPreparation
open Sequence.Limit (reaction)
namespace Loading

variable {F : V5.CIRLoading.Inputs} {A : V5.Target (data F)} {O : V5.CIRLoading.Orders F}
  {B : V5.Bounds O.potential (V5.CIRLoading.directions F)} {μ : ProbabilityMeasure (ℝ × ℝ)}
  {Q : ℝ → ProbabilityMeasure ℝ} (S : V5.Solution A B μ Q) {r s t : ℝ}


open V5.CIRLoading (reciprocal)

theorem moment_transfer (ht : t ∈ Ioc 0 (data F).T) {f : ℝ → ℝ} (hf : Measurable f) :
    (∫ z, f (Y F t z) ∂(S.law : Measure (Paths (data F).T))) =
      ∫ y, f y ∂((S.ν t : Measure (ℝ × ℝ)).map Prod.snd) := by
  rw [factor_integral S (Ioc_subset_Icc_self ht) hf,
    integral_map measurable_snd.aemeasurable hf.aestronglyMeasurable]

theorem first_bound (ht : t ∈ Ioc 0 (data F).T) :
    (∫ z, (Y F t z)⁻¹ ∂(S.law : Measure (Paths (data F).T))) ≤
      1/((params F).c t*(index F-1)) := by
  have hh : 1 < index F := by linarith [O.pos,O.strict]
  rw [moment_transfer S ht (show Measurable (fun y : ℝ => y⁻¹) by fun_prop)]
  exact (factor_transition S ht).inverse_bound hh

theorem uniform_inverse {p y : ℝ} (hp : 0 < p) (hν : p < index F)
    (hy : 0 < y) (hs : ∀ᵐ z ∂(μ : Measure (ℝ × ℝ)), z.2 = y)
    (ht : t ∈ Ioc 0 (data F).T) :
    (∫ z, (Y F t z)^(-p) ∂(S.law : Measure (Paths (data F).T))) ≤
      Transition.inverseCeiling (index F) p (y*(params F).d F.T) := by
  have hu : ∀ᵐ z ∂(μ : Measure (ℝ × ℝ)).map Prod.snd, z = y :=
    (ae_map_iff measurable_snd.aemeasurable (by measurability)).mpr hs
  have hd : (params F).d F.T ≤ (params F).d t :=
    exp_le_exp.mpr (mul_le_mul_of_nonpos_left ht.2 (neg_nonpos.mpr F.hk.le))
  rw [moment_transfer S ht (show Measurable (fun y : ℝ => y^(-p)) by fun_prop)]
  exact (factor_transition S ht).deterministic_bound hy hu (exp_pos _) hd hp hν

def D (F : V5.CIRLoading.Inputs) (t : ℝ) (z : Paths (data F).T) :=
  reciprocal F.g₂ (Y F t z)

theorem power_eq (p t : ℝ) :
    (fun z => D F t z ^ p) =ᵐ[(S.law : Measure (Paths (data F).T))]
      (fun z => (F.g₂^2)^p * (Y F t z)^(-p)) := by
  filter_upwards [Y_nonneg S] with z hz
  rw [D,reciprocal,div_rpow (sq_nonneg _) (hz t),rpow_neg (hz t),div_eq_mul_inv]

theorem sharp {p : ℝ} (hg : 0 < F.g₂) (ht : t ∈ Ioc 0 (data F).T) (hp : 0 ≤ p) :
    Integrable (fun z => D F t z ^ p) (S.law : Measure (Paths (data F).T)) ↔ p < index F := by
  rw [integrable_congr (power_eq S p t),← inverse_moment S ht hp]
  constructor
  · intro h
    have hu := h.const_mul ((F.g₂^2)^p)⁻¹
    simpa only [inv_mul_cancel_left₀ (by positivity : (F.g₂^2)^p ≠ 0)] using hu
  exact fun h => h.const_mul _

theorem uniform {p y : ℝ} (hp : 0 < p) (hν : p < index F)
    (hy : 0 < y) (hs : ∀ᵐ z ∂(μ : Measure (ℝ × ℝ)), z.2 = y)
    (ht : t ∈ Ioc 0 (data F).T) :
    (∫ z, D F t z ^ p ∂(S.law : Measure (Paths (data F).T))) ≤
      (F.g₂^2)^p * Transition.inverseCeiling (index F) p (y*(params F).d F.T) := by
  rw [integral_congr_ae (power_eq S p t),integral_const_mul]
  exact mul_le_mul_of_nonneg_left (uniform_inverse S hp hν hy hs ht) (by positivity)

end Loading


end
end LSV.Calibration.CIR
