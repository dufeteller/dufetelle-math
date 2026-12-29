/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRFrozenLaw

/-! Bounded generator coefficients of a frozen calibrated field. -/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
namespace DufetelleMath.MathematicalFinance
open DufetelleMath.Analysis

open ProbabilityTheory DufetelleMath.MeasureTheory
variable {ν rate T ξ : ℝ} {A C : ℝ → ℝ → ℝ}
local notation "Θ" => Icc (0:ℝ) T
local notation "State" => (ℝ × ℝ)
local notation "Ω" => (Θ → State)
local notation "Traj" => ContinuousMap (↥Θ) State
local notation "ev" => (fun w : Traj => (w : Ω))

variable {a ρ : ℝ × ℝ → ℝ}

/-- The normalized horizontal and mixed coefficients used by the
physical generator are bounded Borel fields with continuous price slices. -/
theorem IsCIRFrozenField.observable (hν : 1 < ν) (hr : 0 < rate)
    (h : IsCIRFrozenField ν rate ξ A C a ρ) :
    IsCIRBoundedField A C ∧ ∀ t, Continuous (A t) ∧ Continuous (C t) := by
  have hp := div_pos hr (zero_lt_one.trans hν)
  have he (t x : ℝ) : A t x = a (t,x) / (rate/ν) :=
    (eq_div_iff hp.ne').mpr ((mul_comm ..).trans (h.variance t x).symm)
  obtain ⟨K,hK⟩ := h.bounded
  have hb (t x : ℝ) : |ρ (t,x)*ξ*Real.sqrt (a (t,x))| ≤ |ξ| * Real.sqrt K := by
    rw [abs_mul,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul (mul_le_of_le_one_left (abs_nonneg _) (h.corr_bound _))
      (Real.sqrt_le_sqrt (hK _)) (Real.sqrt_nonneg _) (abs_nonneg _)
  constructor
  · have hA : (fun z : ℝ × ℝ => A z.1 z.2) = fun z => a z / (rate/ν) := funext fun _ => he _ _
    have hC : (fun z : ℝ × ℝ => C z.1 z.2) = fun z => ρ z*ξ*Real.sqrt (a z) :=
      funext fun _ => h.product _ _
    refine ⟨hA.symm ▸ h.measurable.div_const _,hC.symm ▸
      (h.correlation.mul_const _).mul h.measurable.sqrt,⟨K/(rate/ν),?_⟩,
      ⟨|ξ| * Real.sqrt K,fun t x => (congrArg abs (h.product t x)).le.trans (hb t x)⟩⟩
    intro t x
    rw [he,abs_div,abs_of_pos (h.positive _),abs_of_pos hp]
    exact div_le_div_of_nonneg_right (hK _) hp.le
  · obtain ⟨L,N,hreg⟩ := h.regular
    intro t
    have ha := (hreg t).1.continuous
    have hc := (hreg t).2.continuous
    exact ⟨(ha.div_const (rate/ν)).congr (fun x => (he t x).symm),
      ((hc.mul continuous_const).mul ha.sqrt).congr (fun x => (h.product t x).symm)⟩

end DufetelleMath.MathematicalFinance
