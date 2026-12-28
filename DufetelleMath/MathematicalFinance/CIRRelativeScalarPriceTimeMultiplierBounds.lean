/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRUniformScalarRepresentativeDenominatorBounds
import DufetelleMath.MathematicalFinance.CIRRelativeScalarMultiplierBounds

/-! Uniform pointwise control of leverage multipliers from the physical scalar price jets. -/

open Set

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 850000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

variable {T : ℝ} (hT : 0 ≤ T) {s : ℕ} (hs : 2 ≤ s)
local notation "Θ" => Icc (0 : ℝ) T
local notation "U" => (cirUniformScalarPriceTimeSpace hT s : Type)
local notation "C" => (2 * (Real.sqrt (Real.exp (-Real.sqrt 2)))⁻¹)

attribute [local instance] scalarPriceTimeGroup scalarPriceTimeSpace

/-- Small market, marginal and factor moment jets give a pointwise positive leverage quotient
and control its departure from one together with that of its square root. -/
theorem cirRelativeScalarPriceTimeMultiplier_bounds (h p m : U)
    (hSmall : C*max ‖h‖ (max ‖p‖ ‖m‖) ≤ 1/4) (t : Θ) (x : ℝ) :
    let ε := C*max ‖h‖ (max ‖p‖ ‖m‖)
    let R := ((1+scalarPriceRepresentative hT hs h t x)*(1+scalarPriceRepresentative hT hs p t x))/
      (1+scalarPriceRepresentative hT hs m t x)
    9/20 ≤ R ∧ R ≤ 25/12 ∧ |R-1| ≤ 5*ε ∧ |Real.sqrt R-1| ≤ 5*ε := by
  intro ε R
  have hC : 0 ≤ C := by positivity
  have hε : 0 ≤ ε := mul_nonneg hC ((norm_nonneg h).trans (le_max_left _ _))
  have hPoint (u : U) (hu : ‖u‖ ≤ max ‖h‖ (max ‖p‖ ‖m‖)) :
      |scalarPriceRepresentative hT hs u t x| ≤ ε :=
    ((scalarPriceRepresentative hT hs u t).norm_coe_le_norm x).trans
      ((norm_scalarPriceRepresentative_le hT hs u t).trans (mul_le_mul_of_nonneg_left hu hC))
  exact cirRelativeScalarMultiplier_bounds hε hSmall
    (hPoint h (le_max_left _ _)) (hPoint p ((le_max_left _ _).trans (le_max_right _ _)))
    (hPoint m ((le_max_right _ _).trans (le_max_right _ _)))

end DufetelleMath.MathematicalFinance
