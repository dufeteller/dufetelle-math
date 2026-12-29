/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRContinuousPhysicalLaw
import DufetelleMath.MathematicalFinance.CIRSpaceTimeLaw

/-! Uniform factor moments from the prescribed space-time law. -/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
namespace DufetelleMath.MathematicalFinance
open DufetelleMath.Analysis

open ProbabilityTheory
variable {ν rate T ξ : ℝ} {A C : ℝ → ℝ → ℝ}
local notation "Θ" => Icc (0:ℝ) T
local notation "State" => (ℝ × ℝ)
local notation "Ω" => (Θ → State)
local notation "Traj" => ContinuousMap (↥Θ) State
local notation "ev" => (fun w : Traj => (w : Ω))

/-- A prescribed space-time marginal curve controls the fourth moment of
the factor for an arbitrary realization of its coordinate laws. -/
theorem HasCIRSpaceTimeLaw.coordinateFourth {P : Measure Ω} [IsProbabilityMeasure P]
    {m : Θ → Measure State} (hm : HasCIRSpaceTimeLaw m)
    (hp : ∀ t, P.map (fun w => w t) = m t) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t : Θ, Integrable (fun w => (1 + |(w t).2|)^4) P ∧
      (_root_.MeasureTheory.integral P (fun w => (1 + |(w t).2|)^4)) ≤ M := by
  obtain ⟨hi,hc⟩ := hm.2.2.1 4
  obtain ⟨B,hB⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨8*(1+max 0 B),by positivity,?_⟩
  intro t
  let f (z : State) := |z.2|^4
  have hf : Measurable f := by unfold f; fun_prop
  have he := (measurable_pi_apply t).aemeasurable (μ:=P)
  have hi' : Integrable f (P.map (fun w => w t)) := by rw [hp]; exact hi t
  have hy : Integrable (fun w => f (w t)) P :=
    (integrable_map_measure hf.aestronglyMeasurable he).mp hi'
  have hu : Integrable (fun w => 8 * (1 + f (w t))) P :=
    ((integrable_const (1:ℝ)).add hy).const_mul 8
  have hb (w : Ω) : (1 + |(w t).2|)^4 ≤ 8 * (1 + f (w t)) := by
    have h := add_pow_le (show (0:ℝ) ≤ 1 by norm_num) (abs_nonneg (w t).2) 4
    norm_num [f] at h ⊢
    exact h
  have h₀ : Integrable (fun w => (1 + |(w t).2|)^4) P := by
    refine hu.mono' (Measurable.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun w => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact hb w
  refine ⟨h₀,(integral_mono h₀ hu hb).trans ?_⟩
  rw [integral_const_mul,integral_add (integrable_const (1:ℝ)) hy,
    integral_const,probReal_univ,one_smul,← integral_map he hf.aestronglyMeasurable,hp]
  exact mul_le_mul_of_nonneg_left (add_le_add_right
    (((le_abs_self _).trans (hB t (mem_univ t))).trans (le_max_right _ _)) _) (by norm_num)

end DufetelleMath.MathematicalFinance
