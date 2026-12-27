/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.MeasureTheory.BoundedRealLpMultiplier
import Foundations.MeasureTheory.ProductL2Sections

/-! Strong measurability for pointwise families of bounded multipliers on a separable L² space. -/

open Filter MeasureTheory TopologicalSpace

set_option autoImplicit false
set_option Elab.async false

namespace DufetelleMath.MeasureTheory

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure β} [SFinite μ]
    [SecondCountableTopology (Lp ℝ 2 μ)]

local notation "H" => (Lp ℝ 2 μ : Type _)
noncomputable local instance parametricMultiplierMeasurableSpace : MeasurableSpace H := borel H
noncomputable local instance parametricMultiplierBorelSpace : BorelSpace H := ⟨rfl⟩

/-- Only the action of the multipliers has to be measurable. No topology
on the space of essentially bounded scalar functions is needed. -/
theorem stronglyMeasurable_multiplier_apply
    {b : α → β → ℝ} (hb : Measurable (Function.uncurry b))
    (M : α → H →L[ℝ] H) (he : ∀ t v, M t v =ᵐ[μ] fun z => b t z * v z)
    {f : α → H} (hf : StronglyMeasurable f) :
    StronglyMeasurable (fun t => M t (f t)) := by
  have hm (v : H) : Measurable (fun t => M t v) := by
    let g : α × β → ℝ := fun z => b z.1 z.2 * v z.2
    have hg : Measurable g := hb.mul ((Lp.stronglyMeasurable v).measurable.comp measurable_snd)
    have h (t) : M t v = productL2Section μ g t := by
      have hv : MemLp (fun z => g (t,z)) 2 μ :=
        (Lp.memLp (M t v)).ae_eq (he t v)
      rw [productL2Section,dite_eq_left hv]
      exact Lp.ext ((he t v).trans hv.coeFn_toLp.symm)
    exact (funext h).symm ▸ measurable_productL2Section μ g hg
  have h := measurable_uncurry_of_continuous_of_measurable
    (u := fun v : H => fun t => M t v) (fun t => (M t).continuous) hm
  exact (h.comp (hf.measurable.prodMk measurable_id)).stronglyMeasurable

end DufetelleMath.MeasureTheory
