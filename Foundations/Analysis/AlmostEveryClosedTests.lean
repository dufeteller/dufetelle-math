/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Topology.Bases

/-! Simultaneous almost-everywhere closed tests in a second-countable range. -/

open Filter MeasureTheory Set TopologicalSpace

set_option autoImplicit false

namespace DufetelleMath.MeasureTheory

/-- A family of closed tests on a second-countable state space holds simultaneously
almost everywhere when each individual test does. -/
theorem ae_forall_mem_of_isClosed {α X ι : Type*} [MeasurableSpace α] {μ : Measure α}
    [TopologicalSpace X] [SecondCountableTopology X] (g : α → X) (C : ι → Set X)
    (hClosed : ∀ i, IsClosed (C i)) (h : ∀ i, ∀ᵐ a ∂μ, g a ∈ C i) :
    ∀ᵐ a ∂μ, ∀ i, g a ∈ C i := by
  obtain ⟨J, hJ, hCover⟩ :=
    isOpen_iUnion_countable (fun i => (C i)ᶜ) fun i => (hClosed i).isOpen_compl
  let : Countable J := hJ.to_subtype
  have hCount : ∀ᵐ a ∂μ, ∀ i : J, g a ∈ C i.val :=
    ae_all_iff.mpr fun i => h i.val
  refine hCount.mono fun a ha i => ?_
  by_contra hFail
  have hMember : g a ∈ ⋃ i, (C i)ᶜ := mem_iUnion.mpr ⟨i, hFail⟩
  rw [← hCover] at hMember
  obtain ⟨j, hj, hjFail⟩ := mem_iUnion₂.mp hMember
  exact hjFail (ha ⟨j,hj⟩)

end DufetelleMath.MeasureTheory
