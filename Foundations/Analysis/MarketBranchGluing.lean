import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-! Compatibility of locally unique inverse branches on a shared market edge. -/

open Filter Set
open scoped Topology

set_option autoImplicit false

namespace DufetelleMath.Analysis

/-- Two continuous solutions along a connected edge agree everywhere if
they agree once and their equation has local uniqueness near the first
branch at every edge target. The neighborhood may depend on the target. -/
theorem eq_of_continuous_marketBranches {E P M : Type*}
    [TopologicalSpace E] [PreconnectedSpace E] [TopologicalSpace P] [T2Space P]
    {f g : E → P} {quote : P → M} {target : E → M} (hf : Continuous f) (hg : Continuous g)
    (hF : ∀ z, quote (f z) = target z) (hG : ∀ z, quote (g z) = target z)
    (hUnique : ∀ z, ∃ U ∈ 𝓝 (f z), Set.InjOn quote U)
    {anchor : E} (hAnchor : f anchor = g anchor) :
    f = g := by
  let agreement := {z | f z = g z}
  have hClosed : IsClosed agreement := isClosed_eq hf hg
  have hOpen : IsOpen agreement := by
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    obtain ⟨U,hU,hInj⟩ := hUnique z
    have hUf := hf.continuousAt.preimage_mem_nhds hU
    have hUg : g ⁻¹' U ∈ 𝓝 z := hg.continuousAt.preimage_mem_nhds
      (show U ∈ 𝓝 (g z) from (show f z = g z from hz) ▸ hU)
    filter_upwards [hUf,hUg] with v hvf hvg
    exact hInj hvf hvg ((hF v).trans (hG v).symm)
  have hAll := IsClopen.eq_univ ⟨hClosed,hOpen⟩ (show agreement.Nonempty from ⟨anchor,hAnchor⟩)
  exact funext fun z => show z ∈ agreement from hAll ▸ mem_univ z

end DufetelleMath.Analysis
