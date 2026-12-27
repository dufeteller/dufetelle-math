/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Probability.Kernel.Composition.MeasureComp

/-! Updating one coordinate of a path law using a transition from another coordinate. -/

open MeasureTheory ProbabilityTheory Set

set_option autoImplicit false

namespace DufetelleMath.MeasureTheory

/-- Draw the new value at t from the transition applied at s. Under each
cylinder restriction avoiding t, the other coordinate laws are unchanged
and the law at t is the transition applied to the restricted law at s. -/
theorem exists_appendTransition {ι E : Type*} [MeasurableSpace E]
    (P : Measure (ι → E)) [IsProbabilityMeasure P] (s t : ι) (K : Kernel E E)
    [IsMarkovKernel K] :
    ∃ R : Measure (ι → E), IsProbabilityMeasure R ∧
      ∀ (I : Finset ι), t ∉ I → ∀ B : ι → Set E, (∀ i, MeasurableSet (B i)) →
        let A := {ω : ι → E | ∀ i ∈ I, ω i ∈ B i}
        (∀ u : ι, u ≠ t → (R.restrict A).map (fun ω => ω u) =
          (P.restrict A).map (fun ω => ω u)) ∧
        (R.restrict A).map (fun ω => ω t) = K ∘ₘ (P.restrict A).map (fun ω => ω s) := by
  classical
  let e (i : ι) (ω : ι → E) := ω i
  have he (i : ι) : Measurable (e i) := measurable_pi_apply i
  let L := K.comap (e s) (he s)
  let U (p : (ι → E) × E) := Function.update p.1 t p.2
  have hU : Measurable U := measurable_update'
  let R := (P ⊗ₘ L).map U
  refine ⟨R,by unfold R L; infer_instance,?_⟩
  intro I ht B hB A
  have hA : MeasurableSet A := MeasurableSet.pi I.finite_toSet.countable (fun i _ => hB i)
  have hUA (p : (ι → E) × E) : U p ∈ A ↔ p.1 ∈ A := by
    apply forall_congr'
    intro i
    apply forall_congr'
    intro hi
    have hi' : i ≠ t := fun h => ht (h ▸ hi)
    rw [show U p i = p.1 i from Function.update_of_ne hi' _ _]
  have hR (u : ι) (D : Set E) (hD : MeasurableSet D) :
      ((R.restrict A).map (e u)) D = (P ⊗ₘ L) (U ⁻¹' (e u ⁻¹' D ∩ A)) := by
    rw [Measure.map_apply (he u) hD,Measure.restrict_apply (he u hD)]
    exact Measure.map_apply hU ((he u hD).inter hA)
  constructor
  · intro u hu
    change (R.restrict A).map (e u) = (P.restrict A).map (e u)
    ext D hD
    have hp : U ⁻¹' (e u ⁻¹' D ∩ A) = (e u ⁻¹' D ∩ A) ×ˢ (univ : Set E) := by
      ext p
      change (e u (U p) ∈ D ∧ U p ∈ A) ↔ (e u p.1 ∈ D ∧ p.1 ∈ A) ∧ p.2 ∈ univ
      rw [hUA,show e u (U p) = e u p.1 from Function.update_of_ne hu _ _]
      exact (and_iff_left (mem_univ _)).symm
    rw [hR u D hD,hp,Measure.compProd_apply_prod ((he u hD).inter hA) MeasurableSet.univ,
      Measure.map_apply (he u) hD,Measure.restrict_apply (he u hD)]
    simp
  · change (R.restrict A).map (e t) = K ∘ₘ (P.restrict A).map (e s)
    ext D hD
    have hp : U ⁻¹' (e t ⁻¹' D ∩ A) = A ×ˢ D := by
      ext p
      change (e t (U p) ∈ D ∧ U p ∈ A) ↔ p.1 ∈ A ∧ p.2 ∈ D
      rw [hUA,show e t (U p) = p.2 from Function.update_self _ _ _,and_comm]
    rw [hR t D hD,hp,Measure.compProd_apply_prod hA hD,Measure.bind_apply hD K.aemeasurable,
      lintegral_map (K.measurable_coe hD) (he s)]
    rfl

end DufetelleMath.MeasureTheory
