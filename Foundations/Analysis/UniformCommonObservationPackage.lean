/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.UniformCommonObservations

/-! A uniformly bounded family with its completeness and observation certificates. -/

open Set
open scoped ENNReal

set_option autoImplicit false

namespace DufetelleMath.Analysis

variable {ι : Type*} {E : ι → Type*} {F : Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Package the closed carrier, bounded construction, and shared observation
so that specializations can use the same local normed groups throughout. -/
structure UniformCommonObservationPackage (A : ∀ i, E i →L[ℝ] F) (i₀ : ι) where
  carrier : Submodule ℝ (lp E ⊤)
  complete : CompleteSpace carrier
  observe (u : carrier) (i : ι) : A i (u.val i) = A i₀ (u.val i₀)
  assemble (u : ∀ i, E i) {C : ℝ} (hC : 0 ≤ C) (hB : ∀ i, ‖u i‖ ≤ C)
      (he : ∀ i, A i (u i) = A i₀ (u i₀)) :
    ∃ U : carrier, ‖U‖ ≤ C ∧ ∀ i, U.val i = u i

/-- The closed compatible family with its canonical certificates. -/
noncomputable def uniformCommonObservationPackage [∀ i, CompleteSpace (E i)]
    (A : ∀ i, E i →L[ℝ] F) (i₀ : ι) : UniformCommonObservationPackage A i₀ :=
  { carrier := uniformCommonObservations A i₀
    complete := completeSpace_uniformCommonObservations A i₀
    observe := fun u => (mem_uniformCommonObservations_iff A i₀ u.val).mp u.prop
    assemble := exists_uniformCommonObservations_of_bound A i₀ }

end DufetelleMath.Analysis
