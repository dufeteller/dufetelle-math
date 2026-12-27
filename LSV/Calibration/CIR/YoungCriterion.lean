/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.YoungCross

/-!
# A weighted criterion for suppression of oscillations in (38)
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


def Compensated := ∀ f, Tensor.Regular f →
  ∀ w, Integrable w (base D P μ) →
    Tendsto (fun n => ∫ z, w z*L.fluctuation f n z ∂base D P μ) atTop (𝓝 0)

def Concentrated := ∀ᵐ z ∂base D P μ, ∃ a : Sample, L.Y z = Measure.dirac a

theorem diagonal_of_compensated (hi : Integrable Prod.snd (μ : Measure (ℝ × ℝ)))
    (h : L.Compensated) : L.Diagonal := by
  refine L.diagonal_of_vanishing fun f hf => ?_
  obtain ⟨C,hC⟩ := hf.bound
  have hm := (L.covariance_meas hf.1.continuous.measurable).aestronglyMeasurable
    (μ := base D P μ)
  have he := ae_of_all (base D P μ) (L.covariance_bound hC)
  have hk := Integrable.of_bound hm _ he
  have hh := tendsto_nhds_unique (L.weighted_covariance hi hf hk) (h f hf _ hk)
  have ha := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun z =>
    mul_self_nonneg (L.covariance f z)) (hk.mul_bdd hm he)).mp hh
  exact ha.mono fun _ hz => mul_self_eq_zero.mp hz

theorem concentrated_of_diagonal (hi : Integrable Prod.snd (μ : Measure (ℝ × ℝ)))
    (hd : L.Diagonal) : L.Concentrated := by
  filter_upwards [L.point_mass hi hd] with z hz
  obtain ⟨a,_,he,_⟩ := hz
  exact ⟨a,he⟩

theorem compensated_of_concentrated (hi : Integrable Prod.snd (μ : Measure (ℝ × ℝ)))
    (h : L.Concentrated) : L.Compensated := by
  intro f hf w hw
  have he : (∫ z, w z*L.covariance f z ∂base D P μ) = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [h] with z hz
    obtain ⟨a,ha⟩ := hz
    simp [covariance,average,ha]
  rw [← he]
  exact L.weighted_covariance hi hf hw

theorem criterion (hi : Integrable Prod.snd (μ : Measure (ℝ × ℝ))) :
    L.Compensated ↔ L.Concentrated :=
  ⟨fun h => L.concentrated_of_diagonal hi (L.diagonal_of_compensated hi h),
    L.compensated_of_concentrated hi⟩

end Young

end FirstMoment

end
end LSV.Calibration.CIR
