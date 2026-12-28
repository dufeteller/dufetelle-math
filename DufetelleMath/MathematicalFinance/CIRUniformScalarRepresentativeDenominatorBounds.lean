/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRUniformScalarBoundedEvaluation

/-! A uniform positive denominator margin for small physical scalar price increments. -/

open Set

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 650000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

variable {T : ℝ} (hT : 0 ≤ T) {s : ℕ} (hs : 2 ≤ s)
local notation "Θ" => Icc (0 : ℝ) T
local notation "U" => (cirUniformScalarPriceTimeSpace hT s : Type)
local notation "C" => (2 * (Real.sqrt (Real.exp (-Real.sqrt 2)))⁻¹)

attribute [local instance] scalarPriceTimeGroup scalarPriceTimeSpace

/-- At every date, the bounded continuous physical scalar representative has the uniform jet budget. -/
theorem norm_scalarPriceRepresentative_le (u : U) (t : Θ) :
    ‖scalarPriceRepresentative hT hs u t‖ ≤ C*‖u‖ :=
  (exists_cirUniformScalarPriceTimeSpace_multiplier hT s u ⟨0,by omega⟩).choose_spec.1 t

/-- A small uniform jet yields a positive relative denominator at every date and log-price. -/
theorem scalarPriceRepresentative_add_one_bounds (u : U) (hu : C*‖u‖ ≤ 1/2) (t : Θ) (x : ℝ) :
    (1/2 : ℝ) ≤ 1+scalarPriceRepresentative hT hs u t x ∧
      1+scalarPriceRepresentative hT hs u t x ≤ 3/2 := by
  have h : |scalarPriceRepresentative hT hs u t x| ≤ 1/2 :=
    ((scalarPriceRepresentative hT hs u t).norm_coe_le_norm x).trans
      ((norm_scalarPriceRepresentative_le hT hs u t).trans hu)
  exact ⟨by linarith [(abs_le.mp h).1],by linarith [(abs_le.mp h).2]⟩

end DufetelleMath.MathematicalFinance
