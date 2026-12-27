/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.DynamicEstimates
import LSV.Calibration.CIR.DynamicDispersion

/-!
# Effect of conditional dispersion on the first biased flux at scale one
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5.Parabolic (Field)
open CIR.Dynamic (Budget)
open Sequence.Limit (WeakSolution)
open LSV.Interval (Cylinder Model)
namespace Quadratic.Construction
variable {D : Market} {P : Parameters} {μ : ProbabilityMeasure (ℝ × ℝ)} {m : ℕ}
  (U : Construction D P μ m) {z : ℝ × ℝ} {K p : ℝ}

open LSV.Interval (SectionDerivative)
open Sequence.Limit (expense)

open Flux (radius radius_pos radius_le radius_limit)
open SmoothCut (θ C window)
variable (n : ℕ)

variable (i : ℕ) {j : ℕ}

variable {c B H : ℝ}


/-- Conditional second-moment bound (10.16), stated for the physical density. -/
def Dispersion (c : ℝ) :=
  ∀ᵐ z ∂U.law, Integrable (fun y => y^2*U.h.conditional (z,y)) ray ∧
    (∫ y, y^2*U.h.conditional (z,y) ∂ray) ≤ c*U.M z^2

theorem gate_complement (hz : U.h.Fibre z) : U.Z 0 z = 1-U.ℒ z/U.M z := by
  rw [← U.first_eq hz,← U.unit_mass hz,Z,S,S,S,← integral_sub
    (U.density_row unitWeight hz).1 (U.density_row first hz).1]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  have hp : 0 < y := hy
  simp only [density,testWeight,θ,ite_true,unitWeight,first]
  field_simp
  ring

theorem dispersion_control (hd : U.Dispersion c) :
    ∀ᵐ z ∂U.law, U.M z/U.ℒ z ≤ 1+c*U.M z ∧ U.Z 0 z ≤ c*U.ℒ z := by
  filter_upwards [hd,U.ae_fibres] with z h hz
  let f (y : ℝ) := U.h.conditional (z,y)
  let a := U.M z
  let b := U.ℒ z
  have ha : 0 < a := Physical.mean_pos _ _
  have hb : 0 < b := (U.ℒ_bounds hz).1
  have hi := (U.weight_integrable hz).1
  have he : ∀ᵐ y ∂ray, (2*a*b)*(y*f y) ≤
      a^2*(Mode.weighted.w y*f y)+b^2*(y*f y+y^2*f y) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hu : 0 < y := hy
    have hv : 0 ≤ f y := hz.nonnegative y
    have hg := mul_nonneg hv (sq_nonneg (a-b*(1+y)))
    rw [Mode.w]
    field_simp
    linarith only [hg]
  have hw := integral_mono_ae (hz.moment.const_mul _) ((hi.const_mul _).fun_add
    ((hz.moment.fun_add h.1).const_mul _)) he
  rw [integral_const_mul,integral_add (hi.const_mul _) ((hz.moment.fun_add h.1).const_mul _),
    integral_const_mul,integral_const_mul,integral_add hz.moment h.1,hz.average] at hw
  change (2*a*b)*a ≤ a^2*b+b^2*(a+_) at hw
  have hh : a ≤ b*(1+c*a) := by
    apply le_of_mul_le_mul_left _ (mul_pos ha hb)
    linarith only [hw,mul_le_mul_of_nonneg_left h.2 (sq_nonneg b)]
  rw [U.gate_complement hz]
  change a/b ≤ 1+c*a ∧ 1-b/a ≤ c*b
  exact ⟨(div_le_iff₀ hb).mpr (by linarith),sub_le_comm.mp
    ((le_div_iff₀ ha).mpr (by linarith))⟩
end Quadratic.Construction
end
end LSV.Calibration.CIR
