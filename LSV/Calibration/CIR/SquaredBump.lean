/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.FisherMoments

/-!
# A unit-mass kernel with a scale-independent derivative majorant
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


def bump := entropyScalarKernel 0
def normSq := ∫ x, bump x^2

theorem bump_smooth : ContDiff ℝ ∞ bump := entropyScalarKernel_smooth 0
theorem bump_compact : HasCompactSupport bump := entropyScalarKernel_compact 0

theorem normSq_pos : 0 < normSq := by
  have hi : Integrable (fun x => bump x^2) :=
    (bump_smooth.continuous.pow 2).integrable_of_hasCompactSupport
      (by simpa only [pow_two] using (bump_compact.mul_right (f := bump)))
  refine lt_of_le_of_ne (integral_nonneg (fun _ => sq_nonneg _)) ?_
  intro h
  have hz : (fun x => bump x^2) =ᵐ[volume] (0 : ℝ → ℝ) :=
    (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hi).mp h.symm
  have hb : (∫ x, bump x) = 1 := (entropyScalarBump 0).integral_normed
  have he : (∫ x, bump x) = 0 :=
    integral_eq_zero_of_ae (hz.mono fun _ hx => sq_eq_zero_iff.mp hx)
  linarith

def kernel (δ x : ℝ) := δ/normSq * scalarScaledBump δ x^2
def extra (x : ℝ) := (2*x*deriv bump x)^2/normSq
def shell (δ x : ℝ) := kernel δ x + extra (δ⁻¹*x)/δ

variable {δ : ℝ}

theorem kernel_smooth (δ : ℝ) : ContDiff ℝ ∞ (kernel δ) :=
  contDiff_const.mul ((scalarScaledBump_smooth δ).pow 2)

theorem kernel_support (hδ : 0 < δ) : tsupport (kernel δ) ⊆ Icc (-δ) δ := by
  apply closure_minimal _ isClosed_Icc
  intro x hx
  exact abs_le.mp (le_of_not_gt fun h => hx (by simp [kernel,scalarScaledBump_zero δ hδ x h.le]))

theorem kernel_compact (hδ : 0 < δ) : HasCompactSupport (kernel δ) :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    ((subset_tsupport _).trans (kernel_support hδ))

theorem kernel_integrable (hδ : 0 < δ) : Integrable (kernel δ) :=
  (kernel_smooth δ).continuous.integrable_of_hasCompactSupport (kernel_compact hδ)

theorem kernel_nonneg (hδ : 0 < δ) (x : ℝ) : 0 ≤ kernel δ x :=
  mul_nonneg (div_nonneg hδ.le normSq_pos.le) (sq_nonneg _)

theorem kernel_mass (hδ : 0 < δ) : (∫ x, kernel δ x) = 1 := by
  have hh : kernel δ = fun x => (bump (δ⁻¹*x))^2/δ/normSq := by
    funext x
    unfold kernel scalarScaledBump bump
    rw [show δ⁻¹*x=x/δ by ring]
    have := normSq_pos
    field_simp
  rw [hh,integral_div,integral_div,Measure.integral_comp_inv_mul_left
    (fun x => bump x^2),abs_of_pos hδ,smul_eq_mul,mul_div_cancel_left₀ _ hδ.ne']
  exact div_self normSq_pos.ne'

end Fisher

end
end LSV.Calibration.CIR
