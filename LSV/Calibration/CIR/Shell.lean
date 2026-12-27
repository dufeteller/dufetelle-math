/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.SquaredBump

/-!
# Scale-invariant control of the spatial commutator kernel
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


theorem extra_continuous : Continuous extra := by
  have hd := (contDiff_infty_iff_deriv.mp bump_smooth).2.continuous
  unfold extra
  fun_prop

theorem extra_integrable : Integrable extra := by
  have hc : HasCompactSupport (fun x => 2*x*deriv bump x) := bump_compact.deriv.mul_left
  have hh : HasCompactSupport extra := by
    unfold extra; simp only [pow_two,div_eq_mul_inv]
    exact hc.mul_right.mul_right
  exact extra_continuous.integrable_of_hasCompactSupport hh

theorem shell_continuous (δ : ℝ) : Continuous (shell δ) :=
  (kernel_smooth δ).continuous.add ((extra_continuous.comp
    (continuous_const.mul continuous_id)).div_const _)

theorem shell_bounds (hδ : 0 < δ) (x : ℝ) :
    kernel δ x ≤ shell δ x ∧ (deriv (kernel δ) x * x)^2 ≤ kernel δ x * shell δ x := by
  have hp := normSq_pos
  have hx := kernel_nonneg hδ x
  have he : (deriv (kernel δ) x * x)^2 = kernel δ x * (extra (δ⁻¹*x)/δ) := by
    have hh := ((((scalarScaledBump_smooth δ).differentiable (by simp) x).hasDerivAt).pow 2).const_mul
      (δ/normSq)
    rw [show deriv (kernel δ) x = _ from hh.deriv,scalarScaledBump_deriv]
    simp only [kernel,scalarScaledBump,extra,bump,show δ⁻¹*x=x/δ by ring,
      Nat.cast_ofNat,Nat.reduceSub,pow_one]
    field_simp
  rw [he,shell]
  constructor
  · exact le_add_of_nonneg_right (by unfold extra; positivity)
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hx) hx

theorem shell_mass (hδ : 0 < δ) :
    Integrable (shell δ) ∧ (∫ x, shell δ x) = 1+∫ x, extra x := by
  have hi := (extra_integrable.comp_mul_left' (inv_ne_zero hδ.ne')).div_const δ
  refine ⟨(kernel_integrable hδ).add hi,?_⟩
  unfold shell
  rw [integral_add (kernel_integrable hδ) hi,kernel_mass hδ,integral_div,
    Measure.integral_comp_inv_mul_left,abs_of_pos hδ,smul_eq_mul,mul_div_cancel_left₀ _ hδ.ne']

end Fisher

end
end LSV.Calibration.CIR
