/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.ExponentialFamily
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Topology.ContinuousMap.Bounded.Basic

/-!
# Differentiating the exponential family in a bounded direction

The observable may be unbounded. Only integrability under the base law is
needed. In particular this applies to V at a fixed price.
-/

open MeasureTheory Set Real Filter
open scoped Topology BoundedContinuousFunction
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

/-- The domination works in a full neighbourhood of zero, with the
original measure fixed. -/
theorem integral_exp_direction {ν : Measure ℝ} (g : ℝ →ᵇ ℝ) {k : ℝ → ℝ}
    (hk : Integrable k ν) :
    HasDerivAt (fun s : ℝ => ∫ y, exp (s * g y) * k y ∂ν)
      (∫ y, g y * k y ∂ν) 0 := by
  let F (s y : ℝ) := exp (s * g y) * k y
  let D (s y : ℝ) := exp (s * g y) * g y * k y
  have hm (s : ℝ) : AEStronglyMeasurable (F s) ν :=
    (measurable_const.mul g.continuous.measurable).exp.aestronglyMeasurable.mul
      hk.aestronglyMeasurable
  have hd : AEStronglyMeasurable (D 0) ν :=
    ((measurable_const.mul g.continuous.measurable).exp.mul
      g.continuous.measurable).aestronglyMeasurable.mul hk.aestronglyMeasurable
  have hi : Integrable (F 0) ν := by simpa [F] using hk
  have hb (y s : ℝ) (hs : s ∈ Metric.ball (0 : ℝ) 1) :
      ‖D s y‖ ≤ exp ‖g‖ * ‖g‖ * ‖k y‖ := by
    have hs' : ‖s‖ < 1 := by simpa using Metric.mem_ball.mp hs
    have hle : s * g y ≤ ‖g‖ := by
      calc
        s * g y ≤ ‖s * g y‖ := le_abs_self _
        _ = ‖s‖ * ‖g y‖ := norm_mul _ _
        _ ≤ 1 * ‖g‖ := mul_le_mul hs'.le (g.norm_coe_le_norm y) (norm_nonneg _) zero_le_one
        _ = ‖g‖ := one_mul _
    unfold D
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (exp_pos _).le]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (exp_le_exp.mpr hle) (g.norm_coe_le_norm y)
        (norm_nonneg _) (exp_pos _).le) (norm_nonneg _)
  have he (y s : ℝ) : HasDerivAt (fun r => F r y) (D s y) s := by
    simpa [F,D] using (((hasDerivAt_id' s).mul_const (g y)).exp.mul_const (k y))
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := D)
    (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one) (Eventually.of_forall hm) hi hd
    (ae_of_all _ hb) (hk.norm.const_mul (exp ‖g‖ * ‖g‖))
    (ae_of_all _ fun y s _ => he y s)).2
  simpa only [F,D,zero_mul,exp_zero,one_mul] using h

namespace Fibre

variable {d : Model} {P : Potential d} (f : Fibre P)

def shift (g : ℝ →ᵇ ℝ) (s : ℝ) : Fibre P where
  t := f.t
  ht := f.ht
  a := f.a
  ha := f.ha
  z y := f.z y + s * g y
  mz := f.mz.add (measurable_const.mul g.continuous.measurable)
  bounded := by
    obtain ⟨K,hK⟩ := f.bounded
    refine ⟨K + |s| * ‖g‖,fun y hy => (abs_add_le _ _).trans (add_le_add (hK y hy) ?_)⟩
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (g.norm_coe_le_norm y) (abs_nonneg _)

theorem shift_zero (g : ℝ →ᵇ ℝ) : f.shift g 0 = f := by simp [shift]

theorem exponent_shift (g : ℝ →ᵇ ℝ) (s : ℝ) :
    (f.shift g s).exponent = f.exponent + (fun y => s * g y) := by
  ext y
  simp only [exponent,shift,Pi.add_apply]
  ring

theorem Z_ratio (g : ℝ →ᵇ ℝ) (s : ℝ) :
    (∫ y, exp (s * g y) ∂f.law) = (f.shift g s).Z / f.Z := by
  rw [law, integral_exp_tilted, Z, Z, f.exponent_shift]

theorem deriv_ratio (g : ℝ →ᵇ ℝ) :
    HasDerivAt (fun s => (f.shift g s).Z / f.Z) (∫ y, g y ∂f.law) 0 := by
  simp_rw [← f.Z_ratio]
  simpa only [mul_one] using integral_exp_direction g (integrable_const (μ := f.law) (1 : ℝ))

theorem deriv_logZ (g : ℝ →ᵇ ℝ) :
    HasDerivAt (fun s => log (f.shift g s).Z) (∫ y, g y ∂f.law) 0 := by
  have he : ∀ s, log (f.shift g s).Z =
      log ((f.shift g s).Z / f.Z) + log f.Z := fun s => by
    rw [log_div (f.shift g s).Z_pos.ne' f.Z_pos.ne', sub_add_cancel]
  have h := ((f.deriv_ratio g).log (div_ne_zero (f.shift g 0).Z_pos.ne' f.Z_pos.ne')).add_const
    (log f.Z)
  simp only [f.shift_zero, div_self f.Z_pos.ne', div_one] at h
  simp_rw [he]
  exact h

theorem shift_average (g : ℝ →ᵇ ℝ) (s : ℝ) (k : ℝ → ℝ) :
    (∫ y, k y ∂(f.shift g s).law) =
      (∫ y, exp (s * g y) * k y ∂f.law) / ((f.shift g s).Z / f.Z) := by
  have he : (f.shift g s).law = f.law.tilted (fun y => s * g y) := by
    rw [law,law,tilted_tilted f.integrable_exp,f.exponent_shift]
  rw [he, integral_tilted, ← f.Z_ratio, ← integral_div]
  simp only [smul_eq_mul,div_mul_eq_mul_div]

/-- Covariance formula along an affine perturbation of the exponent. -/
theorem deriv_average (g : ℝ →ᵇ ℝ) {k : ℝ → ℝ} (hk : Integrable k f.law) :
    HasDerivAt (fun s => ∫ y, k y ∂(f.shift g s).law)
      ((∫ y, g y * k y ∂f.law) - (∫ y, k y ∂f.law) * ∫ y, g y ∂f.law) 0 := by
  have hd := (integral_exp_direction g hk).fun_div (f.deriv_ratio g)
    (div_ne_zero (f.shift g 0).Z_pos.ne' f.Z_pos.ne')
  simp only [f.shift_zero,div_self f.Z_pos.ne',one_pow,div_one,mul_one,zero_mul,
    exp_zero,one_mul] at hd
  simp_rw [f.shift_average]
  exact hd

end Fibre
end
end LSV.Interval
