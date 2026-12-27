/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.ReferenceSmoothing

/-!
# Strong L¹ convergence of both regularized densities
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5.Parabolic (Field Bdd)
open scoped ContDiff
namespace Fisher
variable {T ε κ : ℝ}

open ProbabilityTheory
open V5 (averageLaw)
open LSV.Interval (PriceDensity SectionDerivative)
variable {d : V5.Data} {Q : ℝ → ProbabilityMeasure ℝ} {k : ℝ → ℝ} {f g : Field}

variable {δ : ℝ}

variable (q : PriceDensity T Q) {t : ℝ}

open V5 (mesh mesh_pos mesh_limit)
variable {b : Field}


def exactDensity (q : PriceDensity T Q) (b : Field) (z : ℝ × ℝ) :=
  q.q z * b z

theorem exact_positive (h : Multiplier T b) :
    ∀ᵐ z ∂plane T, 0 ≤ exactDensity q b z := by
  filter_upwards [dates T] with z hz
  exact mul_nonneg (q.positive _ hz z.2).le (h.nonnegative _)

theorem exact_integrable (hQ : Continuous Q) (h : Multiplier T b) :
    Integrable (exactDensity q b) (plane T) :=
  (density_transfer q hQ b).1.mp (h.bound.integrable measurable_id)

theorem smooth_integrable (hQ : Continuous Q) (h : Multiplier T b) (hδ : 0 < δ) :
    Integrable (smoothed Q b δ) (plane T) :=
  (average_integral hQ (kernel_smooth _).continuous.measurable
    (kernel_integrable hδ) h.bound.meas (h.bound.integrable measurable_id)).1

theorem smooth_convergence_at {ρ : ℕ → ℝ} (hρ : ∀ n, 0 < ρ n)
    (hr : Tendsto ρ atTop (𝓝 0))
    (hQ : Continuous Q) (h : Multiplier T b) :
    Tendsto (fun n => ∫ z, |smoothed Q b (ρ n) z - exactDensity q b z| ∂plane T)
      atTop (𝓝 0) := by
  refine equal_mass (fun n => smooth_integrable hQ h (hρ n)) (exact_integrable q hQ h)
    (fun n => ae_of_all _ (h.positive (hρ n) Q)) (exact_positive q h) ?_ ?_
  · intro n
    have hh := (average_integral (T := T) hQ (kernel_smooth _).continuous.measurable
      (kernel_integrable (hρ n)) h.bound.meas (h.bound.integrable measurable_id)).2
    rw [kernel_mass (hρ n),one_mul,(density_transfer q hQ b).2] at hh
    exact hh
  filter_upwards [dates T] with z hz
  exact smooth_limit_at q hρ hr h hz z.2

theorem smooth_convergence (hQ : Continuous Q) (h : Multiplier T b) :
    Tendsto (fun n => ∫ z, |smoothed Q b (mesh n) z - exactDensity q b z| ∂plane T)
      atTop (𝓝 0) :=
  smooth_convergence_at q mesh_pos mesh_limit hQ h

end Fisher

end
end LSV.Calibration.CIR
