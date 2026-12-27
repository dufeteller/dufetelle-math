/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.Bases

/-! Equality of continuous processes assembled from equality on product fibers. -/

open Filter MeasureTheory Set

set_option autoImplicit false

namespace DufetelleMath.MeasureTheory

/-- Joint measurability of fixed-time values suffices to assemble
fiberwise equality of continuous processes on the product space. -/
theorem ae_prod_continuous_eq_of_ae_fiber_continuous_eq
    {A Ω I : Type*} [MeasurableSpace A] [MeasurableSpace Ω]
    [TopologicalSpace I] [TopologicalSpace.SeparableSpace I]
    (ν : Measure A) [SFinite ν] (μ : Measure Ω) [SFinite μ]
    (X Y : I → A × Ω → ℝ) (hmX : ∀ t, Measurable (X t)) (hmY : ∀ t, Measurable (Y t))
    (hcX : ∀ᵐ z ∂ν.prod μ, Continuous (X · z))
    (hcY : ∀ᵐ z ∂ν.prod μ, Continuous (Y · z))
    (hEq : ∀ᵐ a ∂ν, ∀ᵐ ω ∂μ, ∀ t, X t (a,ω) = Y t (a,ω)) :
    ∀ᵐ z ∂ν.prod μ, ∀ t, X t z = Y t z := by
  obtain ⟨D,hDc,hDd⟩ := TopologicalSpace.exists_countable_dense I
  let : Countable D := hDc.to_subtype
  have ht (t : D) : ∀ᵐ z ∂ν.prod μ, X t.val z = Y t.val z :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun (hmX t.val) (hmY t.val))).mpr
      (hEq.mono (fun a ha => ha.mono fun ω hω => hω t.val))
  filter_upwards [ae_all_iff.mpr ht,hcX,hcY] with z hz hX hY
  have he : EqOn (fun t => X t z) (fun t => Y t z) D := fun t ht => hz ⟨t,ht⟩
  exact fun t => he.closure hX hY (hDd t)

end DufetelleMath.MeasureTheory
