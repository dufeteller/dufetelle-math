/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRStationaryLocalPricePathUniformInverse

/-! Supremum budgets for the stationary physical lifts into the Bochner coefficients. -/

open MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1300000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ)
local notation "w" => volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight j)
local notation "Θ" => Icc (0 : ℝ) T
local notation "B₀" => (Lp ℝ ⊤ w : Type)

/-- The factor-constant light lift respects the original supremum norm. -/
theorem norm_cirLightBochnerPriceCoefficient_le (hT : 0 ≤ T) (b : C(Θ,B₀)) :
    ‖cirLightBochnerPriceCoefficient hν hr j hT b‖ ≤ ‖b‖ := by
  let B := Lp ℝ ⊤ (cirEnergyMeasure ν rate j false)
  let L := cirLightPriceCoefficientLift hν hr j
  let p : C(Θ,B) := ⟨fun t => L (b t),L.continuous.comp b.continuous⟩
  exact (norm_boundedBochnerTimePath_le hT p).trans
    ((ContinuousMap.norm_le _ (norm_nonneg b)).mpr fun t =>
      (L.norm_map (b t)).trans_le (ContinuousMap.norm_coe_le_norm b t))

/-- Taking the stationary vertical correction constant in time preserves
its common bound. -/
theorem norm_cirStationaryVerticalBochnerTestScore_le (hT : 0 ≤ T) (heavy : Bool) :
    ‖cirStationaryVerticalBochnerTestScore (rate := rate) hν j heavy hT‖ ≤ 1 := by
  let B := Lp ℝ ⊤ (cirEnergyMeasure ν rate j heavy)
  let σ : B := cirStationaryVerticalTestScoreClass (rate := rate) hν j heavy
  exact (norm_boundedBochnerTimePath_le hT (ContinuousMap.const Θ σ)).trans
    ((ContinuousMap.norm_le _ zero_le_one).mpr fun _ => norm_cirStationaryVerticalTestScoreClass_le hν j heavy)

end DufetelleMath.MathematicalFinance
