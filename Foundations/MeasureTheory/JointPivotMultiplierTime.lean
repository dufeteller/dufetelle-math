/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.MeasureTheory.BochnerL2Multiplier
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Order.ProjIcc

/-! Bounded measurable spatial fields evaluated along the clamped time interval. -/

open MeasureTheory Set

set_option autoImplicit false
set_option Elab.async false

namespace DufetelleMath.MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω] {T : ℝ} (μ : Measure Ω)

local notation "Θ" => Icc (0 : ℝ) T
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "H" => (Lp ℝ 2 μ : Type _)
local notation "P" => (Lp H 2 τ : Type _)

/-- A bounded field with measurable spatial slices and pointwise continuous
time profiles acts on Bochner paths without any restriction on the spatial measure. -/
theorem exists_bochnerJointMultiplier (hT : 0 ≤ T) (b : Θ → Ω → ℝ)
    (hm : ∀ t, Measurable (b t)) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ t z, ‖b t z‖ ≤ C) (hc : ∀ z, Continuous (fun t => b t z)) :
    ∃ F : P →L[ℝ] P, ‖F‖ ≤ C ∧ ∀ u : P, ∀ᵐ t ∂τ,
      F u t =ᵐ[μ] fun z => b (projIcc 0 T hT t) z * u t z :=
  exists_bochnerL2Multiplier_of_ae_continuous (μ := μ) («τ» := τ) (b := b)
    (fun t => (hm t).aestronglyMeasurable) (fun t => ae_of_all μ (hb t))
    (ae_of_all μ hc) hC (r := projIcc 0 T hT) continuous_projIcc.aestronglyMeasurable

end DufetelleMath.MeasureTheory
