/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Analysis.Normed.Module.Completion

/-! Closed compatibility of two families of bounded observations. -/

open Set
open scoped ENNReal

set_option autoImplicit false

namespace DufetelleMath.Analysis

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {ι : Type*} {Z : ι → Type*}
  [∀ i, NormedAddCommGroup (Z i)] [∀ i, NormedSpace ℝ (Z i)]

/-- The subspace where every pair of bounded observations agrees. -/
noncomputable def compatibleObservationPairs (f : ∀ i, X →L[ℝ] Z i)
    (g : ∀ i, Y →L[ℝ] Z i) : Submodule ℝ (X × Y) :=
  ⨅ i, ((f i).comp (ContinuousLinearMap.fst ℝ X Y)-(g i).comp (ContinuousLinearMap.snd ℝ X Y)).ker

theorem mem_compatibleObservationPairs_iff (f : ∀ i, X →L[ℝ] Z i)
    (g : ∀ i, Y →L[ℝ] Z i) (x : X × Y) :
    x ∈ compatibleObservationPairs f g ↔ ∀ i, f i x.1 = g i x.2 := by
  simp only [compatibleObservationPairs,Submodule.mem_iInf,LinearMap.mem_ker,ContinuousLinearMap.coe_coe,
    sub_apply,ContinuousLinearMap.comp_apply,sub_eq_zero]
  rfl

theorem isClosed_compatibleObservationPairs (f : ∀ i, X →L[ℝ] Z i) (g : ∀ i, Y →L[ℝ] Z i) :
    IsClosed (compatibleObservationPairs f g : Set (X × Y)) := by
  have he : (compatibleObservationPairs f g : Set (X × Y)) = ⋂ i, {x | f i x.1 = g i x.2} := by
    ext x
    simp only [SetLike.mem_coe,mem_compatibleObservationPairs_iff,mem_iInter,mem_ofPred_eq]
  rw [he]
  exact isClosed_iInter fun i => isClosed_eq ((f i).continuous.comp continuous_fst) ((g i).continuous.comp continuous_snd)

/-- Compatibility at every common order and location is closed in the
product of two complete jet spaces. -/
theorem completeSpace_compatibleObservationPairs [CompleteSpace X] [CompleteSpace Y]
    (f : ∀ i, X →L[ℝ] Z i) (g : ∀ i, Y →L[ℝ] Z i) :
    CompleteSpace (compatibleObservationPairs f g) :=
  (isClosed_compatibleObservationPairs f g).completeSpace_coe

/-- The compatible carrier and its completeness and bounded assembly certificates. -/
structure CompatibleObservationPackage (f : ∀ i, X →L[ℝ] Z i) (g : ∀ i, Y →L[ℝ] Z i) where
  carrier : Submodule ℝ (X × Y)
  complete : CompleteSpace carrier
  assemble (x : X) (y : Y) {B : ℝ} (hx : ‖x‖ ≤ B) (hy : ‖y‖ ≤ B)
    (hxy : ∀ i, f i x = g i y) : ∃ U : carrier, U.val = (x,y) ∧ ‖U‖ ≤ B

/-- The closed compatibility condition supplies the bounded pair assembly. -/
noncomputable def compatibleObservationPackage [CompleteSpace X] [CompleteSpace Y]
    (f : ∀ i, X →L[ℝ] Z i) (g : ∀ i, Y →L[ℝ] Z i) : CompatibleObservationPackage f g where
  carrier := compatibleObservationPairs f g
  complete := completeSpace_compatibleObservationPairs f g
  assemble := by
    intro x y B hx hy hxy
    exact ⟨⟨(x,y),(mem_compatibleObservationPairs_iff f g (x,y)).mpr hxy⟩,rfl,max_le hx hy⟩

end DufetelleMath.Analysis
