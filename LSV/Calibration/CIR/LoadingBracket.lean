/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.LoadingTime

/-!
# The square of the reciprocal diffusion has finite expected integral exactly above index three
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

variable {p y : ℝ}


def accumulated (F : V5.CIRLoading.Inputs) (p : ℝ) (z : Paths (data F).T) :=
  ∫ t, rate F p (t,z) ∂timeline F

theorem finite_time_power (hg : 0 < F.g₂) (hp : 0 < p) (hy : 0 < y)
    (hs : ∀ᵐ z ∂(μ : Measure (ℝ × ℝ)), z.2 = y) :
    Integrable (accumulated F p) (S.law : Measure (Paths (data F).T)) ↔ p < index F := by
  rw [← space_time S hg hp hy hs,integrable_prod_iff' (rate_meas F p).aestronglyMeasurable,
    and_iff_right (pathwise S p)]
  refine integrable_congr ?_
  filter_upwards [rate_norm S p] with z hz
  exact integral_congr_ae (ae_of_all _ fun t => (hz t).symm)

def energy (F : V5.CIRLoading.Inputs) (z : Paths (data F).T) :=
  ∫ t, ((F.σ/F.g₂)*(D F t z)^(3/2:ℝ))^2 ∂timeline F

theorem square_rate : ∀ᵐ z ∂(S.law : Measure (Paths (data F).T)), ∀ t,
    ((F.σ/F.g₂)*(D F t z)^(3/2:ℝ))^2 = (F.σ/F.g₂)^2*rate F 3 (t,z) := by
  filter_upwards [Y_nonneg S] with z hz t
  have hd : 0 ≤ D F t z := div_nonneg (sq_nonneg _) (hz t)
  rw [mul_pow,← rpow_two (D F t z ^ _),← rpow_mul hd,show (3/2:ℝ)*2 = 3 by norm_num]
  rfl

theorem finite_path : ∀ᵐ z ∂(S.law : Measure (Paths (data F).T)),
    Integrable (fun t => ((F.σ/F.g₂)*(D F t z)^(3/2:ℝ))^2) (timeline F) := by
  filter_upwards [pathwise S 3,square_rate S] with z hi he
  exact (hi.const_mul ((F.σ/F.g₂)^2)).congr (ae_of_all _ fun t => (he t).symm)

theorem expected_energy (hg : 0 < F.g₂) (hy : 0 < y)
    (hs : ∀ᵐ z ∂(μ : Measure (ℝ × ℝ)), z.2 = y) :
    Integrable (energy F) (S.law : Measure (Paths (data F).T)) ↔ 3 < index F := by
  have he : energy F =ᵐ[(S.law : Measure (Paths (data F).T))]
      (fun z => (F.σ/F.g₂)^2*accumulated F 3 z) := by
    filter_upwards [square_rate S] with z hz
    rw [energy, integral_congr_ae (ae_of_all _ hz),integral_const_mul]
    rfl
  rw [integrable_congr he,← finite_time_power S hg (by norm_num : (0:ℝ) < 3) hy hs]
  constructor
  · intro h
    have hu := h.const_mul ((F.σ/F.g₂)^2)⁻¹
    have hc := (sq_pos_of_pos (div_pos F.hs hg)).ne'
    simpa only [inv_mul_cancel_left₀ hc] using hu
  exact fun h => h.const_mul _

end Loading


end
end LSV.Calibration.CIR
