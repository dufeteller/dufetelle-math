/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.MeasureTheory.BoundedRealLpMultiplier
import Foundations.Analysis.AnalyticMarkedPropagation

/-! Marking the actual Hilbert density pivot at fixing times. -/

open Filter MeasureTheory
open scoped ENNReal

set_option autoImplicit false

namespace DufetelleMath.Analysis

open DufetelleMath.MeasureTheory

variable {Z : Type*} [MeasurableSpace Z] {μ : Measure Z}
local notation "H" => (Lp ℝ 2 μ : Type _)

/-- A nonnegative bounded Borel mark preserves the positive cone of the
Hilbert density pivot and acts with its own essential bound. -/
theorem boundedPivotMark_positive {m : Z → ℝ} {M : ℝ} (hm : Measurable m) (hM : 0 ≤ M)
    (hb : ∀ᵐ z ∂μ, ‖m z‖ ≤ M) (hNonneg : ∀ᵐ z ∂μ, 0 ≤ m z) :
    let L : H →L[ℝ] H := boundedRealLpMultiplier hm.aestronglyMeasurable hb
    ‖L‖ ≤ M ∧ ∀ u : H, (∀ᵐ z ∂μ, 0 ≤ u z) → ∀ᵐ z ∂μ, 0 ≤ L u z := by
  intro L
  refine ⟨norm_boundedRealLpMultiplier_le hm.aestronglyMeasurable hM hb,?_⟩
  intro u hu
  filter_upwards [boundedRealLpMultiplier_ae hm.aestronglyMeasurable hb u,hNonneg,hu] with z he hz hu'
  change L u z = _ at he
  exact he.symm ▸ mul_nonneg hz hu'

/-- Positive homogeneous interval propagators and positive marks preserve
nonnegative density through any finite schedule. -/
theorem ae_nonneg_markedLinearPropagation {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    (steps : List ((D → H →L[ℝ] H) × (H →L[ℝ] H))) (d : D) (u : H)
    (hs : ∀ s ∈ steps, ∀ v : H, (∀ᵐ z ∂μ, 0 ≤ v z) →
      (∀ᵐ z ∂μ, 0 ≤ s.1 d v z) ∧ (∀ᵐ z ∂μ, 0 ≤ s.2 v z))
    (hu : ∀ᵐ z ∂μ, 0 ≤ u z) :
    ∀ᵐ z ∂μ, 0 ≤ markedLinearPropagation steps d u z := by
  induction steps generalizing u with
  | nil => exact hu
  | cons s steps ih =>
    have hp := hs s (List.mem_cons_self ..)
    have hu' := (hp (s.1 d u) (hp u hu).1).2
    exact ih _ (fun r hr => hs r (List.mem_cons_of_mem _ hr)) hu'

end DufetelleMath.Analysis
