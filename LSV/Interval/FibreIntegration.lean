/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.SlowGrowth
import LSV.Interval.FreeEnergy

/-!
# Integration by parts with a Gibbs weight and the entropy cost

Both arguments use the same zero trace at the ends of the factor
interval. The estimates are made at a single time and price.
-/

open MeasureTheory Set Real Filter
open scoped Topology
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

variable {d : Model} {P : Potential d} {g v v' : ℝ → ℝ}
namespace Fibre
variable (f : Fibre P)

theorem integrable_slow (h : P.Slow f.t v) : Integrable v f.law := by
  obtain ⟨K,_,hk⟩ := h.bound _ (half_pos f.ha)
  apply (integrable_tilted_iff f.integrable_exp _).mpr
  apply (f.integrable_extra.const_mul K).mono'
    (f.measurable_exponent.exp.mul h.measurable).aestronglyMeasurable
  filter_upwards [hk] with y hy
  change ‖exp (f.exponent y) * v y‖ ≤ K * (exp (f.exponent y) * exp (f.a / 2 * P.U (f.t,y)))
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (exp_pos _),mul_left_comm K]
  exact mul_le_mul_of_nonneg_left hy (exp_pos _).le

theorem decays (h : P.Slow f.t v) : P.Decays f.t (fun y => f.u y * v y) := by
  obtain ⟨M,hM⟩ := f.bounded
  obtain ⟨K,hK,hb⟩ := h.bound _ (half_pos f.ha)
  refine ⟨_,half_pos f.ha,exp M * K / f.Z,?_⟩
  filter_upwards [hb,d.ae_factor] with y hy hy'
  rw [abs_mul,abs_of_pos (f.u_pos _)]
  refine (mul_le_mul_of_nonneg_left hy (f.u_pos _).le).trans ?_
  rw [u,div_mul_eq_mul_div,div_mul_eq_mul_div (exp M * K)]
  apply div_le_div_of_nonneg_right _ f.Z_pos.le
  rw [mul_left_comm, mul_comm (exp M),mul_assoc K,← exp_add,← exp_add]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by
    unfold exponent
    linarith [(le_abs_self _).trans (hM y hy')])) hK.le

theorem parts (hu : SectionDerivative d.I f.u (fun y => f.u y * g y))
    (hg : P.Slow f.t g) (hv : P.Slow f.t v) (hv' : P.Slow f.t v')
    (hd : SectionDerivative d.I v v') :
    (∫ y, v' y ∂f.law) = -(∫ y, g y * v y ∂f.law) := by
  have he : SectionDerivative d.I (fun y => f.u y * v y)
      (fun y => f.u y * (g y * v y + v' y)) := by
    simp only [mul_add,← mul_assoc]
    exact hu.mul hd
  have hi := f.integrable_slow (hg.mul hv)
  have hj := f.integrable_slow hv'
  have hz := ((f.decays hv).integral_derivative f.ht he
    (f.integrable_mul (hi.add hj))).1
  have hh : (∫ y, g y * v y + v' y ∂f.law) = 0 := (f.average _).trans hz
  rw [integral_add hi hj] at hh
  linarith

theorem entropy_upper (hu : SectionDerivative d.I f.u (fun y => f.u y * g y))
    (hg : P.Slow f.t g) : f.entropy ≤ ∫ y, |g y| ∂f.law := by
  have hd : P.Decays f.t f.u := by
    simpa only [mul_one] using f.decays (Potential.Slow.const P f.ht 1)
  have hb := (hd.integral_derivative f.ht hu (f.integrable_mul (f.integrable_slow hg))).2
  have hh : ∀ᵐ y ∂f.law, log (f.u y) ≤ ∫ z, |g z| ∂f.law := by
    filter_upwards [f.ac.ae_le hb] with y hy
    rw [f.average]
    simp only [abs_mul,abs_of_pos (f.u_pos _)] at hy
    linarith [Real.log_le_sub_one_of_pos (f.u_pos y)]
  have he := integral_mono_ae f.integrable_log (integrable_const _) hh
  rw [integral_const,probReal_univ,one_smul] at he
  exact he

end Fibre
end
end LSV.Interval
