/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.PeriodicScore
import LSV.ScalarWholeSequenceConvergence

/-!
# Score control for the same scalar law at every positive maturity

Uniqueness is used only for the linear scalar equation. The constant
is independent of the initial law and no initial score is required.
-/

open MeasureTheory Set Real Filter
open scoped Topology ContDiff BoundedContinuousFunction
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

variable {d : Model} {μ : ProbabilityMeasure (ℝ × ℝ)} {A : Target d}

theorem LineTest.off_cell (f : lineTests) :
    ∀ᶠ n in atTop, f.val (0-2*driftTorusRadius n/2) = 0 ∧
      f.val (2*driftTorusRadius n-2*driftTorusRadius n/2) = 0 := by
  obtain ⟨R,hR⟩ := f.property.2.isBounded.subset_closedBall (0 : ℝ)
  rw [Real.closedBall_eq_Icc] at hR
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop R)] with n hn
  have hr : R < driftTorusRadius n := by
    unfold driftTorusRadius
    linarith [Nat.cast_nonneg (α := ℝ) n]
  constructor
  · by_contra h
    linarith [(hR (subset_tsupport _ h)).1]
  · by_contra h
    linarith [(hR (subset_tsupport _ h)).2]

theorem ScalarRealization.centered_tends (Z : ScalarRealization A μ)
    (t : ℝ) (ht : t ∈ Icc 0 d.T) (f : ℝ →ᵇ ℝ) :
    Tendsto (fun n => ∫ x, f x ∂(A.scalarData.scalarCenteredLaw d.T_pos n 0 le_rfl μ t ht :
      Measure ℝ)) atTop (𝓝 (∫ x, f x ∂(Z.Q t : Measure ℝ))) := by
  obtain ⟨ν,_,_,hu,hc⟩ := A.scalarData.scalarCenteredLaw_exists_whole_sequence_limit
    d.T_pos 0 le_rfl μ A.ax A.axx (max A.K 0) (le_max_right _ _) A.mx A.mxx
    A.joint_derivatives A.weak A.continuous
  rw [hu Z.Q Z.equation Z.initial t ht]
  exact (hc f).tendsto_at ⟨t,ht⟩

theorem Target.score_bound (A : Target d) {r s : ℝ} (hrs : r.HolderConjugate s) :
    ∃ C : ℝ, 0 < C ∧ ∀ μ : ProbabilityMeasure (ℝ × ℝ), ∀ Z : ScalarRealization A μ,
      ∀ t ∈ Ioc 0 d.T, ScoreBound (Z.Q t) r s (C * (1 + (1/t)^(r/2))) := by
  obtain ⟨C,hC,hh⟩ := A.scalarData.scalarClassicalDensity_uniform_scores d.T_pos
    (max A.K 0) r (le_max_right _ _) hrs.pos A.ax A.axx A.mx A.mxx A.joint_derivatives A.weak
  refine ⟨C,hC,fun μ Z t ht => ?_⟩
  have ht' : t ∈ Icc 0 d.T := ⟨ht.1.le,ht.2⟩
  apply ScoreBound.of_limit hrs.symm.pos (Z.centered_tends t ht')
  intro f
  filter_upwards [LineTest.off_cell f] with n hn
  exact score_test_bound (A.scalarData.scalarClassicalDensity d.T_pos n 0 le_rfl μ)
    (t := t) ht' f hn.1 hn.2 hrs (hh n 0 le_rfl μ t ht)

end
end LSV.Interval
