/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRScalarSlice

/-! Joint continuity of scalar representatives on the entire time-price domain. -/

open Set
open scoped NNReal

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

private theorem joint_of_price_derivative_bound {I : Type} [TopologicalSpace I]
    (v : I → BoundedContinuousFunction ℝ ℝ) (K : ℝ)
    (hd : ∀ t, Differentiable ℝ (v t)) (hK : ∀ t x, |deriv (v t) x| ≤ K)
    (hc : ∀ x, Continuous fun t => v t x) :
    Continuous (fun t : I × ℝ => v t.1 t.2) := by
  refine continuous_prod_of_continuous_lipschitzWith' _ K.toNNReal ?_ hc
  intro t
  refine lipschitzWith_of_nnnorm_deriv_le (hd t) ?_
  intro x
  apply NNReal.coe_le_coe.mp
  exact (hK t x).trans (Real.le_coe_toNNReal K)

variable {T : ℝ} (hT : 0 ≤ T) {s : ℕ} (hs : 2 ≤ s)

/-- Pointwise time continuity and the common first price derivative bound
give joint continuity, including at both time endpoints. -/
theorem continuous_scalarPriceRepresentative (u : cirScalarBochnerJetDomain hT s) :
    Continuous (fun t : Icc (0 : ℝ) T × ℝ => scalarPriceRepresentative hT hs u t.1 t.2) :=
  joint_of_price_derivative_bound (scalarPriceRepresentative hT hs u)
    ((2 * (Real.sqrt (Real.exp (-Real.sqrt 2)))⁻¹) * cirScalarTimeJetNorm (s := s) hT u)
    (fun t x => (hasDerivAt_scalarPriceRepresentative hT hs u t x).differentiableAt)
    (fun t x => (scalarPriceRepresentative_value_deriv_le hT hs u t x).2)
    (exists_cirUniformScalarPriceTimeSpace_multiplier hT s u ⟨0, by omega⟩).choose_spec.2.1

end DufetelleMath.MathematicalFinance
