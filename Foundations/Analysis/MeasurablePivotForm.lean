/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.PivotActionEquation
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! Weak measurability suffices for actions in a separable Hilbert pair. -/

open Filter MeasureTheory TopologicalSpace Set
open scoped ENNReal

set_option autoImplicit false
set_option Elab.async false

namespace DufetelleMath.Analysis

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] [SeparableSpace V]
local notation "Y" => (V →L[ℝ] ℝ)

/-- A countable dense set of spatial tests distinguishes the elements
of the dual. The Riesz isomorphism gives separability of this dual. -/
theorem stronglyMeasurable_dual_of_eval {Ω : Type*} [MeasurableSpace Ω]
    (f : Ω → Y) (hf : ∀ v, Measurable (fun t => f t v)) :
    StronglyMeasurable f := by
  let e : Y ≃ₜ V := (InnerProductSpace.toDual ℝ V).symm.toHomeomorph
  let _ : SecondCountableTopology Y := e.isInducing.secondCountableTopology
  let _ : MeasurableSpace Y := borel Y
  let _ : BorelSpace Y := ⟨rfl⟩
  let E := fun l : Y => fun i : ℕ => l (denseSeq V i)
  have hc : Continuous E := continuous_pi fun i => continuous_id.clm_apply continuous_const
  have hi : Function.Injective E := by
    intro l r h
    exact DFunLike.coe_injective ((denseRange_denseSeq V).equalizer l.continuous r.continuous h)
  apply Measurable.stronglyMeasurable
  exact (hc.measurableEmbedding hi).measurable_comp_iff.mp
    (Measurable.of_eval fun i => hf (denseSeq V i))

/-- Each form is continuous in the state. For measurability in time
only the pairings with fixed states and tests have to be checked. -/
theorem stronglyMeasurable_form_apply {Ω : Type*} [MeasurableSpace Ω]
    (a : Ω → V →L[ℝ] Y) (ha : ∀ v w, Measurable (fun t => a t v w))
    {u : Ω → V} (hu : StronglyMeasurable u) :
    StronglyMeasurable (fun t => a t (u t)) := by
  let _ : MeasurableSpace V := borel V
  let _ : BorelSpace V := ⟨rfl⟩
  refine stronglyMeasurable_dual_of_eval _ fun w => ?_
  have hm := measurable_uncurry_of_continuous_of_measurable
    (u := fun v t => a t v w) (fun t => ((a t).flip w).continuous) (fun v => ha v w)
  exact hm.comp (hu.measurable.prodMk measurable_id)

end DufetelleMath.Analysis
