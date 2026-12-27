/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Autonomous.GeneralTheorem
import LSV.Autonomous.MultiplicativeBounds
import LSV.Autonomous.MultiplicativeUnique

/-!
# The positive multiplicative example of Remark 1 and Section 8.4
-/

open MeasureTheory Set Real Filter ProbabilityTheory
open scoped Topology ContDiff NNReal ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace LSV.Interval
noncomputable section

variable {d : Model} {P : Potential d} {D : Directions d} {B : Bounds P D}
  {ι : Type} [Fintype ι] {r : ℝ} {μ : ProbabilityMeasure (ℝ × ℝ)} {A : Target d}
open Corollaries Corollaries.Powers
namespace Multiplicative
variable (H : Multiplicative) {m y : ℝ}

/-- With price-dependent correlation the conclusion is weak existence and
the indicated Sobolev range. When correlation is deterministic in time the
same selected law has a strong realization, with no change of moments. -/
theorem calibrated_existence.{u} (A : Target H.model) (hm : 2 < m)
    (μ : ProbabilityMeasure (ℝ × ℝ)) (hi : Initial μ m) :
    ∃ B : Bounds (H.potential hm) H.jet.dirs, B.betaMax = ↑(m/2) ∧
      ∃ S : CalibratedSolution A B μ, Selected S ∧
      (∀ δ > 0, ∀ r : ℝ, 1 < r → r < 2*m/(m+2) →
        Sobolev H.model (H.model.extended S.p) δ r ∧
        ∀ K > 0, LogRegular H.T (H.model.denominator S.p) δ K r) ∧
      ((∀ t ∈ Icc 0 H.T, ∀ x, H.ρ (t,x) = H.ρ (t,0)) → StronglyRealizable.{u} S) := by
  obtain ⟨B,hB⟩ := H.bounds hm
  obtain ⟨S,hS⟩ := calibrated_weak_existence_log A B μ (H.initial hm hi)
  refine ⟨B,hB,S,hS,?_,fun hρ => hS.strongly_realizable (H.autonomous hρ) H.unique⟩
  intro δ hδ r hr hr'
  have ha := H.allows hm hB hr hr'
  exact ⟨S.regularity δ hδ r ha,fun K hK => hS.log_regular δ hδ K hK r ha⟩

end Multiplicative

end
end LSV.Interval
