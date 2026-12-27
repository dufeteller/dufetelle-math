/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.Reciprocal

/-!
# The normalized reciprocal contracts the centred second moment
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
  {reg : Regime} (U : Construction D P μ m reg) {z : ℝ × ℝ} {K p : ℝ}

open LSV.Interval (SectionDerivative)
open Sequence.Limit (expense)


open Flux (radius radius_pos radius_le radius_limit)
variable (n : ℕ)


/-- The two normalized multipliers cross at most once. This pointwise
comparison replaces differentiation in the regularization parameter. -/
theorem crossing {y ε M B : ℝ} (hy : 0 < y) (he : 0 < ε) (hb : 0 < B) :
    let a := M*y⁻¹
    let x := (y+ε)⁻¹/B
    let t := (1-M*B)/(ε*B)
    (x-1)^2 ≤ a^2 - 2*t*(a-x) - 2*x + 1 := by
  intro a x t
  have hh : x-t = y/ε*(a-x) := by
    unfold a x t
    field_simp
    ring
  have hu : 0 ≤ (x-t)*(a-x) := by
    rw [hh,mul_assoc,← pow_two]
    positivity
  nlinarith only [hu,sq_nonneg (a-x)]

def variation (z : ℝ × ℝ) (y : ℝ) :=
  ((invWeight n).w y / U.R n z-1)^2 * U.root (z,y)^2

theorem normalized_variance (hz : U.h.Fibre z) (hi : U.Reverse z) :
    Integrable (U.variation n z) ray ∧
    (∫ y, U.variation n z y ∂ray) ≤ U.M z*U.reverse z-1 := by
  have hp : 0 < U.M z := Physical.mean_pos _ _
  have hb := (U.invWeight_range n hz).1
  obtain ⟨hi₁,he₁⟩ := U.inv_row hz
  obtain ⟨hi₂,he₂⟩ := U.inv_square hz hi
  have hj := (U.density_row (invWeight n) hz).1
  let t := (1-U.M z*U.R n z)/(radius n*U.R n z)
  have sub {f g : ℝ → ℝ} (hf : Integrable f ray) (hg : Integrable g ray) :
      Integrable (fun y => f y - g y) ray := hf.sub hg
  have hy := sub (hi₁.const_mul (U.M z)) (hj.div_const (U.R n z))
  have hk := sub (hi₂.const_mul (U.M z^2)) (hy.const_mul (2*t))
  have hl := sub hk ((hj.div_const (U.R n z)).const_mul 2)
  have hm := hl.fun_add hz.biased.1
  have hu : ∀ᵐ y ∂ray, ‖U.variation n z y‖ ≤
      U.M z^2 * ((y⁻¹)^2*U.root (z,y)^2) -
      2*t*(U.M z*(y⁻¹ * U.root (z,y)^2) - U.density (invWeight n) (z,y)/U.R n z) -
      2*(U.density (invWeight n) (z,y)/U.R n z) + U.root (z,y)^2 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy'
    have h := crossing (M := U.M z) hy' (radius_pos n) hb
    rw [variation,Real.norm_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_right h (sq_nonneg (U.root (z,y)))).trans_eq
      (by unfold density; dsimp [t,invWeight];ring)
  have hv : Measurable (U.variation n z) :=
    ((((invWeight n).meas.div_const _).sub measurable_const).pow_const 2).mul
      (((U.h.root_measurable .price).comp (measurable_const.prodMk measurable_id)).pow_const 2)
  refine ⟨hm.mono' hv.aestronglyMeasurable hu,(le_abs_self _).trans
    ((norm_integral_le_of_norm_le hm hu).trans ?_)⟩
  rw [integral_add hl hz.biased.1,integral_sub hk ((hj.div_const _).const_mul _),
    integral_sub (hi₂.const_mul _) (hy.const_mul _),integral_const_mul,integral_const_mul,
    integral_sub (hi₁.const_mul _) (hj.div_const _),integral_const_mul,integral_div,
    integral_const_mul,integral_div,hz.biased.2,he₁,he₂]
  change U.M z^2*(U.reverse z/U.M z) - 2*t*(U.M z*(U.M z)⁻¹ - U.R n z/U.R n z) -
    2*(U.R n z/U.R n z)+1 ≤ _
  rw [mul_inv_cancel₀ hp.ne',div_self hb.ne']
  field_simp
  linarith
end Quadratic.Construction
end
end LSV.Calibration.CIR
