/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRStationaryBochnerPhysicalBudget

/-! Historical light coefficient and vertical score from the common stationary lifts. -/

open Filter MeasureTheory Set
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
local notation "B" => (Lp ℝ ⊤ (cirEnergyMeasure ν rate j false) : Type)
local notation "τ" => volume.restrict (Ioc 0 T)

/-- The unified time-dependent weight lift agrees with the original
light-factor constant lift. -/
theorem cirBochnerPriceCoefficientWeight_light (hT : 0 ≤ T) (b : C(Θ,B₀)) :
    cirBochnerPriceCoefficientWeight hν hr j false hT b = cirLightBochnerPriceCoefficient hν hr j hT b := by
  let p : C(Θ,B) := ⟨fun t => cirPriceCoefficientLiftWeight hν hr j false (b t),
    (cirPriceCoefficientLiftWeight hν hr j false).continuous.comp b.continuous⟩
  let q : C(Θ,B) := ⟨fun t => cirLightPriceCoefficientLift hν hr j (b t),
    (cirLightPriceCoefficientLift hν hr j).continuous.comp b.continuous⟩
  have h : p = q := ContinuousMap.ext fun t => cirPriceCoefficientLiftWeight_light hν hr j (b t)
  exact congrArg (fun u : C(Θ,B) => boundedBochnerTimePath hT u) h

/-- There is no logarithmic vertical correction at the light weight. -/
theorem cirStationaryVerticalTestScoreClass_light_eq_zero :
    cirStationaryVerticalTestScoreClass (rate := rate) hν j false = 0 := by
  apply Lp.ext
  have h := cirStationaryVerticalTestScoreClass_ae (rate := rate) hν j false
  have hZero : (0 : B) =ᵐ[cirEnergyMeasure ν rate j false] fun _ => 0 := Lp.coeFn_zero _ _ _
  exact (show cirStationaryVerticalTestScoreClass (rate := rate) hν j false =ᵐ[cirEnergyMeasure ν rate j false] fun _ => 0
    from by simpa only [Bool.false_eq_true,ite_false] using h).trans hZero.symm

/-- The light vertical test score is also zero as a Bochner class. -/
theorem cirStationaryVerticalBochnerTestScore_light_eq_zero (hT : 0 ≤ T) :
    cirStationaryVerticalBochnerTestScore (rate := rate) hν j false hT = 0 := by
  let σ : B := cirStationaryVerticalTestScoreClass (rate := rate) hν j false
  have hσ : σ = 0 := cirStationaryVerticalTestScoreClass_light_eq_zero (rate := rate) hν j
  change boundedBochnerTimePath hT (ContinuousMap.const Θ σ) = 0
  have hConst : (ContinuousMap.const Θ σ) = (0 : C(Θ,B)) := ContinuousMap.ext fun _ => hσ
  exact (congrArg (fun u : C(Θ,B) => boundedBochnerTimePath hT u) hConst).trans
    ((boundedBochnerTimePathCLM_apply hT (0 : C(Θ,B))).symm.trans (map_zero (boundedBochnerTimePathCLM hT)))

end DufetelleMath.MathematicalFinance
