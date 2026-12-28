/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRScalarBochnerJet
import DufetelleMath.MathematicalFinance.CIRUniformScalarBoundedEvaluation

/-! Faithful order-zero traces for uniform scalar price moments. -/

open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

variable {T : ℝ} (hT : 0 ≤ T) (s : ℕ)
local notation "Θ" => Icc (0 : ℝ) T
local notation "U" => cirScalarBochnerJetDomain hT s
local notation "hw" => continuous_cirScalarPriceWeight
local notation "hp" => cirScalarPriceWeight_pos
local notation "μ[" j "]" => volume.withDensity (ENNReal.ofReal ∘ cirScalarPriceWeight j)

attribute [local instance] scalarPriceTimeGroup scalarPriceTimeSpace
attribute [local instance] scalarUniformAmbientTower scalarUniformGroup scalarUniformNormedSpace scalarUniformModule

/-- The order-zero trajectories determine all weak price derivatives and
the extra derivative in the square-time coordinate. -/
theorem cirUniformScalarPriceTimeSpace_ext {u v : U}
    (h : ∀ (j : ℤ) (t : Θ), ((u.val j).val.1 t).val 0 = ((v.val j).val.1 t).val 0) : u = v := by
  apply Subtype.ext
  apply lp.ext
  funext j
  apply weightedScalarPriceTimeJet_trace_injective (hw j) (hp j) hT s
  apply ContinuousMap.ext
  intro t
  exact weightedScalarPriceJet_value_injective (hw j) (hp j) s (h j t)

end DufetelleMath.MathematicalFinance
