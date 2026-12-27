/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.Shell

/-!
# Cauchy bounds for both terms in a localized price flux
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


def base (δ : ℝ) (Q : ℝ → ProbabilityMeasure ℝ) := averageLaw Q (kernel δ) (fun _ => 1)
def lobe (δ x : ℝ) := kernel δ x + |deriv (kernel δ) x*x|
def size (q : PriceDensity T Q) (z : ℝ × ℝ) := 1+|q.score z|
def small (δ : ℝ) (q : PriceDensity T Q) := averageLaw Q (kernel δ) (size q)
def large (δ : ℝ) (q : PriceDensity T Q) := averageLaw Q (lobe δ) (size q)
def expense (δ : ℝ) (q : PriceDensity T Q) := averageLaw Q (shell δ) (source q)

theorem lobe_continuous (δ : ℝ) : Continuous (lobe δ) :=
  (kernel_smooth δ).continuous.add
    (((contDiff_infty_iff_deriv.mp (kernel_smooth δ)).2.continuous.mul continuous_id).abs)

theorem lobe_bounds (hδ : 0 < δ) (x : ℝ) :
    kernel δ x ≤ lobe δ x ∧ lobe δ x^2 ≤ 4*kernel δ x*shell δ x := by
  obtain ⟨hl,hu⟩ := shell_bounds hδ x
  have hh := mul_le_mul_of_nonneg_left hl (kernel_nonneg hδ x)
  unfold lobe
  refine ⟨le_add_of_nonneg_right (abs_nonneg _),?_⟩
  nlinarith only [hh,hu,sq_nonneg (kernel δ x - |deriv (kernel δ) x*x|),
    sq_abs (deriv (kernel δ) x*x)]

theorem size_bounds (q : PriceDensity T Q) (z : ℝ × ℝ) :
    size q z^2 ≤ 4*source q z ∧ size q z^4 ≤ 8*source q z := by
  unfold size source
  have hh := sq_abs (q.score z)
  have he : (1+|q.score z|)^2 ≤ 2*(1+q.score z^2) := by
    nlinarith [sq_nonneg (1-|q.score z|)]
  constructor
  · nlinarith [sq_nonneg (1-q.score z^2)]
  nlinarith [pow_le_pow_left₀ (sq_nonneg _) he 2,sq_nonneg (1-q.score z^2)]

theorem source_pos (q : PriceDensity T Q) (z : ℝ × ℝ) : 0 ≤ source q z := by
  unfold source
  positivity

theorem size_measurable (q : PriceDensity T Q) : Measurable (size q) :=
  measurable_const.add (continuous_abs.measurable.comp q.score_measurable)

theorem base_nonneg (hδ : 0 < δ) (Q : ℝ → ProbabilityMeasure ℝ) (z : ℝ × ℝ) :
    0 ≤ base δ Q z := integral_nonneg fun _ => mul_nonneg (kernel_nonneg hδ _) zero_le_one

theorem expense_nonneg (hδ : 0 < δ) (q : PriceDensity T Q) (z : ℝ × ℝ) :
    0 ≤ expense δ q z := integral_nonneg fun _ => mul_nonneg
      ((kernel_nonneg hδ _).trans (shell_bounds hδ _).1) (source_pos q _)

theorem shell_compact (hδ : 0 < δ) : HasCompactSupport (shell δ) := by
  unfold shell
  refine (kernel_compact hδ).add ?_
  have h : HasCompactSupport (fun x => 2*x*deriv bump x) := bump_compact.deriv.mul_left
  have hh : HasCompactSupport extra := by
    unfold extra
    simp only [pow_two,div_eq_mul_inv]
    exact h.mul_right.mul_right
  have hc : HasCompactSupport (fun x => extra (δ⁻¹*x)) :=
    hh.comp_homeomorph (Homeomorph.mulLeft₀ _ (inv_ne_zero hδ.ne'))
  simp only [div_eq_mul_inv]
  exact hc.mul_right

end Fisher

end
end LSV.Calibration.CIR
