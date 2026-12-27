/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.YoungDiagonal

/-!
# Cross terms from the two scalar weak limits and the joint limit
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

namespace Young
variable {F : ∀ n, Step D P μ n} (L : Young F)


variable {f : ℝ → ℝ} {w : ℝ × ℝ → ℝ}

def fluctuation (f : ℝ → ℝ) (n : ℕ) (z : ℝ × ℝ) :=
  (R f (L.observation n z) - L.average (R f) z) *
    (S f (L.observation n z) - L.average (S f) z)

theorem weighted_covariance (hi : Integrable Prod.snd (μ : Measure (ℝ × ℝ)))
    (hf : Tensor.Regular f) (hw : Integrable w (base D P μ)) :
    Tendsto (fun n => ∫ z, w z*L.fluctuation f n z ∂base D P μ)
      atTop (𝓝 (∫ z, w z*L.covariance f z ∂base D P μ)) := by
  obtain ⟨A,hA⟩ := hf.bound
  have hc := (norm_nonneg _).trans (hA 0)
  have hr := R_meas hf.1.continuous.measurable
  have hs := S_meas hf.1.continuous.measurable
  have ha := hw.mul_bdd (L.average_meas hr).aestronglyMeasurable
    (ae_of_all _ (L.average_bound (R_bound hA)))
  have hb := hw.mul_bdd (L.average_meas hs).aestronglyMeasurable
    (ae_of_all _ (L.average_bound (S_bound hA)))
  have hv := ha.mul_bdd (L.average_meas hs).aestronglyMeasurable
    (ae_of_all _ (L.average_bound (S_bound hA)))
  have hrs : Measurable (fun a => R f a*S f a) := hr.mul hs
  have hu := hw.mul_bdd (L.average_meas hrs).aestronglyMeasurable
    (c := A*A) (ae_of_all _ (L.average_bound (by
      intro a
      rw [norm_mul]
      exact mul_le_mul (R_bound hA a) (S_bound hA a) (norm_nonneg _) hc)))
  have h₁ := L.weak_product hi hf.1.continuous hf.2 hf.1.continuous hf.2 w hw
  have h₂ := L.weak_S hi hf.1.continuous hf.2 _ ha
  have h₃ := L.weak_R hf.1.continuous hf.2 _ hb
  have he : (∫ z, w z*L.covariance f z ∂base D P μ) =
      (∫ z, w z*L.average (fun a => R f a*S f a) z ∂base D P μ) -
      ∫ z, w z*L.average (R f) z*L.average (S f) z ∂base D P μ := by
    rw [← integral_sub hu hv]
    exact integral_congr_ae (ae_of_all _ fun z => by simp [covariance,mul_sub,mul_assoc])
  rw [he]
  have h₄ := h₃.sub_const (∫ z, w z*L.average (S f) z*L.average (R f) z ∂base D P μ)
  rw [sub_self] at h₄
  have ht := (h₁.sub h₂).sub h₄
  rw [sub_zero] at ht
  refine ht.congr (fun n => ?_)
  have hm : Measurable (L.observation n) := (F _).sample_meas
  have hm₂ := ha.mul_bdd (hs.comp hm).aestronglyMeasurable
    (ae_of_all _ fun z => S_bound hA _)
  have hm₃ := hb.mul_bdd (hr.comp hm).aestronglyMeasurable
    (ae_of_all _ fun z => R_bound hA _)
  have hm₄ := hb.mul_bdd (L.average_meas hr).aestronglyMeasurable
    (ae_of_all _ (L.average_bound (R_bound hA)))
  have hm₅ := hw.mul_bdd (hrs.comp hm).aestronglyMeasurable
    (c := A*A) (ae_of_all _ fun z => by
      simp only [Function.comp_apply,norm_mul]
      exact mul_le_mul (R_bound hA _) (S_bound hA _) (norm_nonneg _) hc)
  simp only [Function.comp_def] at hm₂ hm₃ hm₅
  rw [← integral_sub hm₅ hm₂,← integral_sub hm₃ hm₄]
  erw [← integral_sub (hm₅.sub hm₂) (hm₃.sub hm₄)]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [Pi.sub_apply,fluctuation]
  ring

end Young

end FirstMoment

end
end LSV.Calibration.CIR
