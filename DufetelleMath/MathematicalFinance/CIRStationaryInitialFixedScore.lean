/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRStationaryInitialPriceCoefficientPaths
import DufetelleMath.MathematicalFinance.CIRStationaryPricePathJetOrbits
import DufetelleMath.MathematicalFinance.CIRStationaryLightBochnerAgreement

/-! The stationary operator score is a fixed spatial test on each initial interval. -/

open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

variable {b ν rate T : ℝ} (hb : 1 ≤ b) (hν : 1 < ν) (hr : 0 < rate) (j : ℝ) (heavy : Bool) (hT : 0 ≤ T)

local notation "μ" => cirEnergyMeasure ν rate j heavy
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "L" => cirStationaryOperatorPriceScorePath (T := T) (zero_le_one.trans hb) j

/-- Fixed score in the stationary spatial band, also at duration zero. -/
noncomputable def cirStationaryOperatorScoreClass : Lp ℝ ⊤ μ :=
  cirPriceCoefficientLiftWeight hν hr j heavy ((cirBoundedPriceCoefficientPath j L) ⟨0,le_rfl,hT⟩)

/-- The native Bochner test score is almost everywhere this same spatial class. -/
theorem cirStationaryOperatorScoreClass_ae :
    ∀ᵐ t ∂τ, cirBochnerPriceCoefficientWeight hν hr j heavy hT (cirBoundedPriceCoefficientPath j L) t =
      cirStationaryOperatorScoreClass hb hν hr j heavy hT := by
  let c := cirBoundedPriceCoefficientPath j L
  let P := cirPriceCoefficientLiftWeight hν hr j heavy
  let f : C(Icc (0 : ℝ) T, ↥(Lp ℝ ⊤ μ)) := ⟨fun t => P (c t), P.continuous.comp c.continuous⟩
  filter_upwards [boundedBochnerTimePath_ae hT f] with t ht
  exact ht

theorem cirStationaryOperatorScoreClass_light_ae :
    ∀ᵐ t ∂τ, cirLightBochnerPriceCoefficient hν hr j hT (cirBoundedPriceCoefficientPath j L) t =
      cirStationaryOperatorScoreClass hb hν hr j false hT := by
  rw [← cirBochnerPriceCoefficientWeight_light hν hr j hT]
  exact cirStationaryOperatorScoreClass_ae hb hν hr j false hT

end DufetelleMath.MathematicalFinance
