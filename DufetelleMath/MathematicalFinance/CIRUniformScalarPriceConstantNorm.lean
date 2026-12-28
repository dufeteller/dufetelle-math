/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRUniformScalarPriceMass
import Foundations.Analysis.WeightedScalarPriceTimeConstant

/-! Local scalar constant budgets with a common stationary mass. -/

open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 550000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

local notation "μ[" j "]" => volume.withDensity (ENNReal.ofReal ∘ cirScalarPriceWeight j)
local notation "hw" => continuous_cirScalarPriceWeight
local notation "hp" => cirScalarPriceWeight_pos

attribute [local instance] cirScalarPriceWeight_finite

private theorem norm_spatialConstantLp_le (j : ℤ) (c : ℝ) :
    ‖Lp.const 2 (μ[j]) c‖ ≤ ‖c‖*Real.sqrt cirUniformScalarPriceMass.toReal := by
  refine (Lp.norm_const_le 2 (μ[j]) c).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  rw [show 1 / (2 : ℝ≥0∞).toReal = (1/2 : ℝ) by norm_num,← Real.sqrt_eq_rpow,measureReal_def]
  exact Real.sqrt_le_sqrt (ENNReal.toReal_mono cirUniformScalarPriceMass_ne_top (cirScalarPriceWeight_univ_le j))

variable {T : ℝ} (hT : 0 ≤ T) (s : ℕ)

/-- At each weight the constant path costs the same upper bound. -/
theorem norm_cirScalarPriceTimeJet_constant_le (j : ℤ) (c : ℝ) :
    ‖weightedScalarPriceTimeJet_constant (hw j) (hp j) hT s c‖ ≤
      max 1 (Real.sqrt T)*(‖c‖*Real.sqrt cirUniformScalarPriceMass.toReal) :=
  (norm_weightedScalarPriceTimeJet_constant_le (hw j) (hp j) hT s c).trans
    (mul_le_mul_of_nonneg_left (norm_spatialConstantLp_le j c) (zero_le_one.trans (le_max_left _ _)))

end DufetelleMath.MathematicalFinance
