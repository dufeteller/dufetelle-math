/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.ZeroTraceEvolutionCoefficientClass

/-! Essential-norm bounds for the spatial part of the evolution operator. -/

open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 140000

namespace DufetelleMath.Analysis

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {T : ℝ}

local notation "τ" => volume.restrict (Ioc 0 T)
local notation "Y" => (X →L[ℝ] ℝ)
local notation "S" => ↥(Lp (X →L[ℝ] Y) ⊤ τ)
local notation "B" => ↥(Lp Y 2 τ)
local notation "U" => ↥(Lp X 2 τ)

/-- The spatial part of the graph operator has norm at most the essential
supremum of the spatial form. The constant is independent of the pivot. -/
theorem norm_zeroTraceEvolutionSpatialClassMap_le (J : X →L[ℝ] Y) (a : S) :
    ‖zeroTraceEvolutionSpatialClassMap J a‖ ≤ ‖a‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg a)
  intro u
  have hu : ‖u.val.1‖ ≤ ‖u‖ := le_max_left _ _
  refine (show ‖lpTopOperatorFamily τ 2 a u.val.1‖ ≤ ‖a‖*‖u.val.1‖ from ?_).trans
    (mul_le_mul_of_nonneg_left hu (norm_nonneg a))
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [lpTopOperatorFamily_ae a u.val.1,ae_norm_le_boundedBochnerClass a] with t hs ha
  rw [hs]
  exact ((a t).le_opNorm _).trans (mul_le_mul_of_nonneg_right ha (norm_nonneg _))

end DufetelleMath.Analysis
