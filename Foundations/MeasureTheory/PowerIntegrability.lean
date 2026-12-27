/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.MeasureTheory.Function.L1Space.Integrable

/-!
# Integrable powers and Lᵖ

For nonnegative real-valued functions, integrability of a positive power
implies membership in the corresponding Lᵖ space.
-/

open MeasureTheory
open scoped ENNReal

namespace LSV

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- An integrable positive power of an almost-everywhere nonnegative
function gives a finite Lᵖ seminorm. -/
theorem nonnegative_memLp_of_power (f : Ω → ℝ) (A : ℝ) (hA : 0 < A)
    (hf : AEStronglyMeasurable f μ) (hf0 : ∀ᵐ x ∂μ, 0 ≤ f x)
    (hi : Integrable (fun x => (f x)^A) μ) : MemLp f (ENNReal.ofReal A) μ := by
  have hh : Integrable (fun x => ‖f x‖^A) μ := hi.congr (hf0.mono (fun x hx => by change (f x)^A=‖f x‖^A; rw [Real.norm_of_nonneg hx]))
  have he := integrable_norm_rpow_iff hf (ENNReal.ofReal_pos.mpr hA).ne' ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal hA.le] at he
  exact he.mp hh

end LSV
