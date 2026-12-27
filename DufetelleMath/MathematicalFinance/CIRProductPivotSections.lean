/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.ProductL2SectionBandMultiplier
import DufetelleMath.MathematicalFinance.CIRPhysicalPriceCoefficientWeights
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-! Factor-valued realization of the actual weighted stationary CIR pivots. -/

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1500000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis DufetelleMath.MeasureTheory

local instance : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩

variable {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ) (heavy : Bool)

local notation "w" => volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight j)
local notation "γ" => (gammaMeasure ν rate).withDensity (fun y => ENNReal.ofReal (if heavy then 1+y else 1))
local notation "P" => (Lp ℝ 2 (cirEnergyMeasure ν rate j heavy) : Type)
local notation "H" => (Lp ℝ 2 γ : Type)

/-- The pivot at either stationary weight is realized in Bochner `L²`
with its original weighted-gamma fibres and no change of norm. -/
noncomputable def cirProductPivotSections : P →ₗᵢ[ℝ] Lp H 2 w := by
  let _ : IsFiniteMeasure γ := cirFactorEnergyMeasure_finite hν hr heavy
  exact productL2SectionLinearIsometry w γ

/-- The fibre realization retains the physical field almost everywhere
in price and factor. -/
theorem cirProductPivotSections_apply_ae (u : P) :
    ∀ᵐ x ∂w, (fun y => cirProductPivotSections hν hr j heavy u x y) =ᵐ[γ] fun y => u (x,y) := by
  let _ : IsFiniteMeasure γ := cirFactorEnergyMeasure_finite hν hr heavy
  exact productL2SectionLinearIsometry_apply_ae w γ u

/-- The physical price-only coefficient acts on the actual CIR pivot by
pointwise scalar multiplication of its factor-valued sections. -/
theorem cirProductPivotSections_coefficientMul (b : Lp ℝ ⊤ w) (u : P) :
    cirProductPivotSections hν hr j heavy (bochnerScalarMul (p := 2) (cirPriceCoefficientLiftWeight hν hr j heavy b) u) =
      bochnerScalarMul (p := 2) b (cirProductPivotSections hν hr j heavy u) := by
  let _ : IsFiniteMeasure γ := cirFactorEnergyMeasure_finite hν hr heavy
  exact productL2Section_bochnerScalarMul w γ b (cirPriceCoefficientLiftWeight hν hr j heavy b) u
    (cirPriceCoefficientLiftWeight_ae hν hr j heavy b)

end DufetelleMath.MathematicalFinance
