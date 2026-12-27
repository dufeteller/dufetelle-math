/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.ReferenceFlux
import LSV.Calibration.CIR.ReferenceSecond

/-!
# Linear envelopes for the scalar convolutions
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

variable (H : V5.Target d) (q : PriceDensity d.T Q) (hQ : V5.PriceEquation d.a d.T Q)

open V5 (mesh mesh_pos mesh_limit weighted weighted_bdd weighted_dx weighted_eq)


variable {q} {t x A : ℝ}

theorem lobe_compact (hδ : 0 < δ) : HasCompactSupport (lobe δ) :=
  (kernel_compact hδ).add ((kernel_compact hδ).deriv.mul_right.abs)

theorem Section.size_integrable (h : Section d q t) :
    Integrable (fun y => size q (t,y)) (Q t : Measure ℝ) :=
  (integrable_const _).add h.first.abs

theorem Section.large_integrable (h : Section d q t) (hδ : 0 < δ) (x : ℝ) :
    Integrable (fun y => lobe δ (x-y)*size q (t,y)) (Q t : Measure ℝ) :=
  convolution_integrable (lobe_continuous δ) (lobe_compact hδ) h.size_integrable x

theorem Section.small_integrable (h : Section d q t) (hδ : 0 < δ) (x : ℝ) :
    Integrable (fun y => kernel δ (x-y)*size q (t,y)) (Q t : Measure ℝ) :=
  convolution_integrable (kernel_smooth δ).continuous (kernel_compact hδ) h.size_integrable x

theorem size_nonneg (q : PriceDensity T Q) (z : ℝ × ℝ) : 0 ≤ size q z := by
  unfold size
  positivity

theorem small_nonneg (hδ : 0 < δ) (q : PriceDensity T Q) (z : ℝ × ℝ) :
    0 ≤ small δ q z :=
  integral_nonneg fun _ => mul_nonneg (kernel_nonneg hδ _) (size_nonneg _ _)

theorem large_nonneg (hδ : 0 < δ) (q : PriceDensity T Q) (z : ℝ × ℝ) :
    0 ≤ large δ q z :=
  integral_nonneg fun _ => mul_nonneg ((kernel_nonneg hδ _).trans (lobe_bounds hδ _).1)
    (size_nonneg _ _)

theorem Section.small_bound (h : Section d q t) (hδ : 0 < δ) (x : ℝ)
    (ha : ∀ᵐ y ∂(Q t : Measure ℝ), |f (t,y)| ≤ A*size q (t,y)) :
    |averageLaw Q (kernel δ) f (t,x)| ≤ A*small δ q (t,x) := by
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le ((h.small_integrable hδ x).const_mul A) ?_).trans_eq ?_
  · filter_upwards [ha] with y hy
    rw [norm_mul,Real.norm_of_nonneg (kernel_nonneg hδ _),Real.norm_eq_abs,mul_left_comm A]
    exact mul_le_mul_of_nonneg_left hy (kernel_nonneg hδ _)
  rw [integral_const_mul]
  rfl

theorem Section.large_bound (h : Section d q t) (hδ : 0 < δ) (x : ℝ)
    {F G : ℝ → ℝ}
    (ha : ∀ᵐ y ∂(Q t : Measure ℝ), |F y| ≤ A*size q (t,y) ∧
      |G y| ≤ |x-y| * (A*size q (t,y))) :
    |∫ y, kernel δ (x-y)*F y + deriv (kernel δ) (x-y)*G y ∂(Q t : Measure ℝ)| ≤
      A*large δ q (t,x) := by
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le ((h.large_integrable hδ x).const_mul A) ?_).trans_eq ?_
  · filter_upwards [ha] with y hy
    rw [Real.norm_eq_abs]
    refine (abs_add_le ..).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg (kernel_nonneg hδ _)]
    refine (add_le_add (mul_le_mul_of_nonneg_left hy.1 (kernel_nonneg hδ _))
      (mul_le_mul_of_nonneg_left hy.2 (abs_nonneg _))).trans_eq ?_
    rw [lobe,abs_mul]
    ring
  rw [integral_const_mul]
  rfl

end Fisher

end
end LSV.Calibration.CIR
