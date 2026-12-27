/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRStationaryLightBochnerAgreement
import DufetelleMath.MathematicalFinance.CIRFiniteEnergyMeasure
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions

/-! Bounded continuous physical price data in the stationary coefficient classes. -/

open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace DufetelleMath.MathematicalFinance

variable {T ν rate : ℝ} (j : ℝ)
local notation "Θ" => Icc (0 : ℝ) T
local notation "A" => BoundedContinuousFunction ℝ ℝ
local notation "w" => volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight j)
local notation "B₀" => (Lp ℝ ⊤ w : Type)

/-- The canonical contractive inclusion of a continuous bounded price
coefficient in the essential supremum space of any price band. -/
noncomputable def cirBoundedPriceCoefficient : A →L[ℝ] B₀ :=
  let : IsFiniteMeasure w := cirPriceBandMeasure_finite j
  BoundedContinuousFunction.toLp ⊤ w ℝ

theorem norm_cirBoundedPriceCoefficient_le : ‖cirBoundedPriceCoefficient j‖ ≤ 1 := by
  let : IsFiniteMeasure w := cirPriceBandMeasure_finite j
  simpa only [cirBoundedPriceCoefficient,ENNReal.toReal_top,inv_zero,Real.rpow_zero] using
    (BoundedContinuousFunction.toLp_norm_le (p := ⊤) (μ := w) (𝕜 := ℝ) (α := ℝ) (E := ℝ))

/-- The canonical inclusion keeps the original physical representative. -/
theorem cirBoundedPriceCoefficient_ae (b : A) : cirBoundedPriceCoefficient j b =ᵐ[w] b := by
  let : IsFiniteMeasure w := cirPriceBandMeasure_finite j
  exact BoundedContinuousFunction.coeFn_toLp ⊤ w ℝ b

/-- Transfer a continuous-in-time bounded price path to the physical
essential-supremum coefficient path used by the parabolic solver. -/
noncomputable def cirBoundedPriceCoefficientPath (b : C(Θ,A)) : C(Θ,B₀) :=
  ⟨fun t => cirBoundedPriceCoefficient j (b t),(cirBoundedPriceCoefficient j).continuous.comp b.continuous⟩

/-- The uniform price norm controls the Bochner input at all centers. -/
theorem norm_cirBoundedPriceCoefficientPath_le (b : C(Θ,A)) : ‖cirBoundedPriceCoefficientPath j b‖ ≤ ‖b‖ := by
  apply (ContinuousMap.norm_le _ (norm_nonneg b)).mpr
  intro t
  exact (((cirBoundedPriceCoefficient j).le_of_opNorm_le (norm_cirBoundedPriceCoefficient_le j) (b t)).trans_eq
    (one_mul _)).trans (ContinuousMap.norm_coe_le_norm b t)

/-- The same continuous field is represented in both energy weights by
the canonical price-only lift. -/
theorem cirPriceCoefficientLiftWeight_boundedPriceCoefficient_ae (hν : 1 < ν) (hr : 0 < rate)
    (heavy : Bool) (b : A) :
    cirPriceCoefficientLiftWeight hν hr j heavy (cirBoundedPriceCoefficient j b) =ᵐ[cirEnergyMeasure ν rate j heavy]
      fun z => b z.1 := by
  let η := (ProbabilityTheory.gammaMeasure ν rate).withDensity (fun y => ENNReal.ofReal (if heavy then 1+y else 1))
  let : IsFiniteMeasure η := cirFactorEnergyMeasure_finite hν hr heavy
  have hfst : Measure.QuasiMeasurePreserving Prod.fst (cirEnergyMeasure ν rate j heavy) w :=
    Measure.quasiMeasurePreserving_fst (ν := η)
  exact (cirPriceCoefficientLiftWeight_ae hν hr j heavy _).trans
    (hfst.ae_eq_comp (cirBoundedPriceCoefficient_ae j b))

/-- The continuous price lower bound is an essential lower bound in
any of the price-band coefficient classes. -/
theorem cirBoundedPriceCoefficient_lower (b : A) {m : ℝ} (hb : ∀ x, m ≤ b x) :
    ∀ᵐ x ∂w, m ≤ cirBoundedPriceCoefficient j b x :=
  (cirBoundedPriceCoefficient_ae j b).mono (fun x hx => hx.symm ▸ hb x)

end DufetelleMath.MathematicalFinance
