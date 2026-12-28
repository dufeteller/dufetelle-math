/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.MeasureTheory.TransitionPathLaw
import Foundations.MeasureTheory.L2KernelFlow

/-! From almost everywhere operator identities to a path law starting from the initial reference. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

set_option autoImplicit false

namespace DufetelleMath.MeasureTheory

variable {ι E : Type*} [LinearOrder ι] [MeasurableSpace E]

variable {μ : Measure E} {Q : ι → Measure E} {K : ι → ι → Kernel E E}
  {F : ι → ι → Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ}

/-- Start the evolution at the first date. At later dates its marginals can
differ from the moving references, but they are dominated by those references. -/
theorem IsL2KernelFlow.consistent (h : IsL2KernelFlow Q F K)
    {a : ι} (ha : ∀ t, a ≤ t) :
    IsConsistentTransitionFamily (fun t => K a t ∘ₘ Q a) K := by
  refine ⟨h.markov,?_,?_⟩
  · intro s t hst
    rw [Measure.comp_assoc]
    exact Measure.comp_congr (h.compose a s t (ha s) hst)
  intro s t u hst htu
  exact (h.dominated a s (ha s)).ae_eq (h.compose s t u hst htu)

/-- All observation dates are on one probability space, including when the clock
is uncountable. No regularity of sample paths is built into this assertion. -/
theorem IsL2KernelFlow.exists_pathLaw [TopologicalSpace E] [PolishSpace E]
    [BorelSpace E] [Nonempty E] (h : IsL2KernelFlow Q F K)
    {a : ι} (ha : ∀ t, a ≤ t) [IsProbabilityMeasure (Q a)] :
    ∃ P : Measure (ι → E), IsProbabilityMeasure P ∧
      HasTransitionLaw (fun t => K a t ∘ₘ Q a) K P ∧
      P.map (fun ω => ω a) = Q a ∧ ∀ t, P.map (fun ω => ω t) ≪ Q t := by
  have hp (t : ι) : IsProbabilityMeasure (K a t ∘ₘ Q a) := by
    have := h.markov a t
    infer_instance
  obtain ⟨P,hP,hg⟩ := (h.consistent ha).exists_pathLaw
  refine ⟨P,hP,hg,?_,fun t => ?_⟩
  · rw [hg.marginal,h.diagonal,Measure.id_comp]
  rw [hg.marginal]
  exact h.dominated a t (ha t)

end DufetelleMath.MeasureTheory
