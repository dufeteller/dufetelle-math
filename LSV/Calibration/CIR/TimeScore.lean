/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.PriceParts
import LSV.Calibration.CIR.EnergyIdentity
import LSV.Calibration.FluxEstimates.ScalarSlicing
import LSV.Interval.ScalarHypotheses

/-!
# The temporal score hypothesis (T) in tensor tests
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open scoped ContDiff
namespace Score

def priceTest (Q : ℝ → ProbabilityMeasure ℝ) (φ : scalarCompactTests) (s : ℝ) :=
  ∫ x, φ x ∂(Q s : Measure ℝ)

def pair (Q : ℝ → ProbabilityMeasure ℝ) (B : ℝ × ℝ → ℝ) (φ : scalarCompactTests) (s : ℝ) :=
  ∫ x, B (s,x)*φ x ∂(Q s : Measure ℝ)

def square (Q : ℝ → ProbabilityMeasure ℝ) (B : ℝ × ℝ → ℝ) (s : ℝ) :=
  ∫ x, B (s,x)^2 ∂(Q s : Measure ℝ)

/-- The time derivative of Q equals B Q in distributions on the open time
interval, tested against products of scalar smooth functions. -/
structure TimeScore (T : ℝ) (Q : ℝ → ProbabilityMeasure ℝ) (B : ℝ × ℝ → ℝ) : Prop where
  measurable : Measurable B
  fibre : ∀ᵐ s ∂volume.restrict (Ioc 0 T),
    Integrable (fun x => B (s,x)^2) (Q s : Measure ℝ)
  budget : IntegrableOn (fun s => s^2*square Q B s) (Ioc 0 T)
  weak : ∀ φ : scalarCompactTests, ∀ θ : ℝ → ℝ, ContDiff ℝ ∞ θ → HasCompactSupport θ →
    tsupport θ ⊆ Ioo 0 T →
    (∫ s, pair Q B φ s * θ s) = -(∫ s, priceTest Q φ s * deriv θ s)

variable {T : ℝ} {Q : ℝ → ProbabilityMeasure ℝ} {B : ℝ × ℝ → ℝ} (h : TimeScore T Q B)
include h

theorem TimeScore.first :
    ∀ᵐ s ∂volume.restrict (Ioc 0 T), Integrable (fun x => B (s,x)) (Q s : Measure ℝ) := by
  filter_upwards [h.fibre] with s hs
  refine ((integrable_const (1:ℝ)).add hs).mono'
    (h.measurable.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable ?_
  exact ae_of_all _ fun x => by
    change |B (s,x)| ≤ 1+B (s,x)^2
    nlinarith [sq_nonneg (|B (s,x)|-1),sq_abs (B (s,x))]

theorem TimeScore.local_pair (hc : Continuous Q) (φ : scalarCompactTests) :
    LocallyIntegrableOn (pair Q B φ) (Ioo 0 T) volume := by
  obtain ⟨K,hK⟩ := φ.property.2.exists_bound_of_continuous φ.property.1.continuous
  have hp := (norm_nonneg (φ 0)).trans (hK 0)
  have hm : StronglyMeasurable (pair Q B φ) := scalar_narrow_pairing_measurable Q hc
    (fun z => B z * φ z.2) (h.measurable.mul (φ.property.1.continuous.measurable.comp measurable_snd))
  intro t ht
  let a := t/2
  have ha : 0 < a := half_pos ht.1
  have hs : Ioc a T ⊆ Ioc 0 T := Ioc_subset_Ioc_left ha.le
  refine ⟨Ioc a T,mem_nhdsWithin_of_mem_nhds (Ioc_mem_nhds (half_lt_self ht.1) ht.2),?_⟩
  have hi := (h.budget.mono_set hs).div_const (a^2)
  refine (((integrableOn_const (C := (1:ℝ)) measure_Ioc_lt_top.ne).add hi).mul_const K).mono'
    hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc,
    ae_mono (Measure.restrict_mono_set _ hs) h.fibre] with s hst hj
  let F (x : ℝ) := (1+B (s,x)^2)*K
  have hf : Integrable F (Q s : Measure ℝ) := ((integrable_const _).add hj).mul_const _
  have hb (x : ℝ) : ‖B (s,x)*φ x‖ ≤ F x := by
    rw [norm_mul]
    exact mul_le_mul (by
      rw [Real.norm_eq_abs]
      nlinarith [sq_nonneg (|B (s,x)|-1),sq_abs (B (s,x))]) (hK x) (norm_nonneg _) (by positivity)
  have hg := hf.mono' ((h.measurable.comp (measurable_const.prodMk measurable_id)).mul
    φ.property.1.continuous.measurable).aestronglyMeasurable (ae_of_all _ hb)
  refine (norm_integral_le_integral_norm _).trans ((integral_mono hg.norm hf hb).trans ?_)
  unfold F
  rw [integral_mul_const,integral_add (integrable_const _) hj,integral_const,probReal_univ,one_smul]
  refine mul_le_mul_of_nonneg_right (add_le_add le_rfl ?_) hp
  rw [le_div_iff₀ (sq_pos_of_pos ha),mul_comm]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha.le hst.1.le 2)
    (integral_nonneg fun _ => sq_nonneg _)

end Score

end
end LSV.Calibration.CIR
