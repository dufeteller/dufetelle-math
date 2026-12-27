/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.ProjectionBalance

/-!
# A bounded representation of the normalized mixed coordinate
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

open LSV.Interval (Balance DominatedLimit Point point measurable_point)
open Tensor (Regular generator)
open Young (R S draw)
variable {u f : ℝ → ℝ}

namespace Projection


open Young (R_bound S_bound readLaw R_meas S_meas)
open Rigidity (Admissible)

def multiplier : BoundedContinuousFunction Sample ℝ :=
  .ofNormedAddCommGroup (fun a => √a.mean/(1+a.mean))
    (Sample.mean_continuous.sqrt.div (continuous_const.add Sample.mean_continuous)
      (fun a => (add_pos_of_pos_of_nonneg one_pos a.nonnegative).ne')) 1 (by
        intro a
        have hh := add_pos_of_pos_of_nonneg one_pos a.nonnegative
        rw [Real.norm_of_nonneg (div_nonneg (sqrt_nonneg _) hh.le),div_le_iff₀ hh]
        nlinarith [sq_sqrt a.nonnegative,sq_nonneg (√a.mean-1),a.nonnegative])

theorem multiplier_bound (a : Sample) : ‖multiplier a‖ ≤ 1 := by
  have hh := add_pos_of_pos_of_nonneg one_pos a.nonnegative
  change ‖√a.mean/(1+a.mean)‖ ≤ 1
  rw [Real.norm_of_nonneg (div_nonneg (sqrt_nonneg _) hh.le),div_le_iff₀ hh]
  nlinarith [sq_sqrt a.nonnegative,sq_nonneg (√a.mean-1),a.nonnegative]

def mixed (g : ℝ → ℝ) (a : Sample) :=
  multiplier a * R (timesId g) a + multiplier a * S g a

theorem mixed_meas (hf : Measurable f) : Measurable (mixed f) :=
  (multiplier.continuous.measurable.mul
    (R_meas (measurable_id.mul hf))).add (multiplier.continuous.measurable.mul (S_meas hf))

theorem mixed_bound (hf : Regular f) : ∃ K : ℝ, ∀ a, ‖mixed f a‖ ≤ K := by
  obtain ⟨A,hA⟩ := (timesId_regular hf).bound
  obtain ⟨B,hB⟩ := hf.bound
  refine ⟨1*A+1*B,fun a => (norm_add_le ..).trans ?_⟩
  rw [norm_mul,norm_mul]
  exact add_le_add (mul_le_mul (multiplier_bound a) (R_bound hA a) (norm_nonneg _) zero_le_one)
    (mul_le_mul (multiplier_bound a) (S_bound hB a) (norm_nonneg _) zero_le_one)

theorem mixed_eq (f : ℝ → ℝ) (a : Sample) (ha : Admissible a.state) :
    mixed f a = R (timesId f) a / √a.mean := by
  have he : R (timesId f) a = a.mean*S f a := Young.numerator f a ha
  have hh : 0 < a.mean := ha.bias.positive
  have hp := Real.sqrt_pos_of_pos hh
  unfold mixed
  rw [he,show multiplier a = √a.mean/(1+a.mean) by rfl]
  field_simp
  ring_nf
  rw [Real.sq_sqrt hh.le]
  ring

theorem cross_eq (D : Market) (P : Parameters) (f : ℝ → ℝ) (z : ℝ × ℝ)
    (a : Sample) (ha : Admissible a.state) :
    cross D P f z a = D.ρ z*P.σ*√(D.a z) * mixed (deriv f) a := by
  rw [cross,mixed_eq _ _ ha]
  ring

theorem cross_bound (D : Market) (P : Parameters) (hf : Regular f) :
    ∃ B, ∀ z : ℝ × ℝ, z.1 ∈ Icc 0 D.T → ∀ a : Sample, Admissible a.state →
      ‖cross D P f z a‖ ≤ B := by
  obtain ⟨A,hA⟩ := mixed_bound hf.slope
  refine ⟨1*‖P.σ‖*√D.H.hi*A,fun z hz a ha => ?_⟩
  rw [cross_eq _ _ _ _ _ ha,norm_mul,norm_mul,norm_mul,
    Real.norm_of_nonneg (sqrt_nonneg _)]
  have he : ‖D.ρ z‖ ≤ 1 := (D.bound _ hz z.2).trans D.strict.le
  exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right he (norm_nonneg _))
    (Real.sqrt_le_sqrt (D.H.bounds _ hz z.2).2) (sqrt_nonneg _) (by positivity))
    (hA a) (norm_nonneg _) (by positivity)

end Projection

end FirstMoment

end
end LSV.Calibration.CIR
