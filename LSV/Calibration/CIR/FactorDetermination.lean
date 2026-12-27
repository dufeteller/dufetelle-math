/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.Transition
import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# Uniqueness of the CIR marginal from the real Laplace transform
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open HestonPreparation
namespace Transition
variable {ν c d : ℝ} {μ η : Measure ℝ} [IsProbabilityMeasure η]
  (H : Transition ν c d μ η)


variable {ζ : Measure ℝ} [IsProbabilityMeasure ζ]
open Polynomial

include H in
theorem polynomial (J : Transition ν c d μ ζ) (p : Polynomial ℝ) :
    Integrable (fun y => p.eval (exp (-y))) η ∧
    Integrable (fun y => p.eval (exp (-y))) ζ ∧
    (∫ y, p.eval (exp (-y)) ∂η) = ∫ y, p.eval (exp (-y)) ∂ζ := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [eval_add]
    exact ⟨hp.1.fun_add hq.1,hp.2.1.fun_add hq.2.1,by
      rw [integral_add hp.1 hq.1,integral_add hp.2.1 hq.2.1,hp.2.2,hq.2.2]⟩
  | monomial n a =>
    rcases n.eq_zero_or_pos with h|h
    · simp [h]
    have hn : (0:ℝ) < n := by exact_mod_cast h
    have he (y : ℝ) : exp (-y)^n = exp (-(y*n)) := by rw [← exp_nat_mul]; congr 1; ring
    simp only [eval_monomial,he]
    refine ⟨(integrable_exp H.nonnegative hn.le).const_mul a,
      (integrable_exp J.nonnegative hn.le).const_mul a,?_⟩
    rw [integral_const_mul,integral_const_mul]
    exact congrArg (a * ·) ((H.transform _ hn).trans (J.transform _ hn).symm)

include H in
theorem marginal_unique (J : Transition ν c d μ ζ) : η = ζ := by
  let f (y : ℝ) := exp (-y)
  have hf : Measurable f := by unfold f; fun_prop
  have he : η.map f = ζ.map f := by
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun g => ?_
    rw [integral_map hf.aemeasurable g.continuous.measurable.aestronglyMeasurable,
      integral_map hf.aemeasurable g.continuous.measurable.aestronglyMeasurable]
    apply (show ∀ x y : ℝ, (∀ ε > 0, |x-y| ≤ ε) → x = y from by
      intro x y he
      by_contra hn
      have hp := abs_pos.mpr (sub_ne_zero.mpr hn)
      exact (half_lt_self hp).not_ge (he _ (half_pos hp)))
    intro ε hε
    obtain ⟨p,hp⟩ := exists_polynomial_near_of_continuousOn 0 1 g g.continuous.continuousOn
      (ε/2) (half_pos hε)
    obtain ⟨ha,hb,hc⟩ := H.polynomial J p
    have aux (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (hρ : ∀ᵐ y ∂ρ, 0 ≤ y)
        (hi : Integrable (fun y => p.eval (f y)) ρ) :
        |(∫ y, p.eval (f y) ∂ρ) - ∫ y, g (f y) ∂ρ| ≤ ε/2 := by
      have hg := (g.integrable (μ := ρ.map f)).comp_measurable hf
      rw [← integral_sub hi (show Integrable (fun y => g (f y)) ρ from hg),← Real.norm_eq_abs]
      refine (norm_integral_le_of_norm_le_const (C := ε/2) ?_).trans (by simp)
      filter_upwards [hρ] with y hy
      rw [Real.norm_eq_abs]
      exact (hp _ ⟨(exp_pos _).le,exp_le_one_iff.mpr (neg_nonpos.mpr hy)⟩).le
    have h₁ := abs_le.mp (aux η H.nonnegative ha)
    have h₂ := abs_le.mp (aux ζ J.nonnegative hb)
    change (∫ y, p.eval (f y) ∂η) = ∫ y, p.eval (f y) ∂ζ at hc
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have hu := congrArg (Measure.map (fun x : ℝ => -log x)) he
  rw [Measure.map_map (by fun_prop) hf,Measure.map_map (by fun_prop) hf] at hu
  simpa [f,Function.comp_def] using hu

end Transition

end
end LSV.Calibration.CIR
