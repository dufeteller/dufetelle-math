/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRUnitPriceBandRestriction
import Foundations.Analysis.ContinuousBandMixedProducts
import Foundations.Analysis.BoundedBochnerTimePathCLM

/-! Weighted scalar inputs in the two complementary time-price band products. -/

open MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] (j : ℝ)
local notation "I" => Icc j (j+1)
local notation "μI" => volume.comap (Subtype.val : I → ℝ)
local notation "μe" => volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight j)
local notation "C_I" => (Real.exp (Real.sqrt 2)) ^ ((1 : ℝ)/2)

/-- Lebesgue measure on the compact unit band is finite. -/
theorem isFiniteMeasure_cirUnitPriceBand : IsFiniteMeasure μI := by
  constructor
  have h := measurePreserving_subtype_coe (μa := (volume : Measure ℝ)) (s := I) measurableSet_Icc
  have he := h.measure_preimage (s := univ) MeasurableSet.univ
  rw [preimage_univ,Measure.restrict_apply MeasurableSet.univ,univ_inter,Real.volume_Icc] at he
  exact he.trans_lt ENNReal.ofReal_lt_top

attribute [local instance] isFiniteMeasure_cirUnitPriceBand

/-- Restricting the scalar input and applying a continuous fibre-band map gives a bounded mixed product. -/
theorem norm_cirWeightedBandMixedProduct_flip_le {Time : Type*} [MeasurableSpace Time] (τ : Measure Time)
    (P : X →L[ℝ] C(I,E)) (f : Lp X 2 τ) (b : Lp (Lp ℝ 2 μe) ⊤ τ) :
    let R := cirUnitPriceBandRestriction (X := ℝ) j
    ‖bochnerBilinearMixed (continuousBandVectorMul (μ := μI) (X := E)).flip
      (R.compLpL ⊤ τ b) (P.compLpL 2 τ f)‖ ≤ (C_I*‖b‖)*(‖P‖*‖f‖) := by
  intro R
  have hR : ‖R.compLpL ⊤ τ‖ ≤ C_I :=
    (ContinuousLinearMap.norm_compLpL_le (p := ⊤) (μ := τ) R).trans (norm_cirUnitPriceBandRestriction_le j)
  have hP := ContinuousLinearMap.norm_compLpL_le (p := 2) (μ := τ) P
  exact (norm_mixedContinuousBandVectorMul_flip_le (R.compLpL ⊤ τ b) (P.compLpL 2 τ f)).trans
    (mul_le_mul ((R.compLpL ⊤ τ).le_of_opNorm_le hR b) ((P.compLpL 2 τ).le_of_opNorm_le hP f)
      (norm_nonneg _) (mul_nonneg (by positivity) (norm_nonneg _)))

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
/-- A continuous time-price fibre can multiply a weighted scalar measured in the square-time norm. -/
theorem norm_cirWeightedBandMixedProduct_le {T : ℝ} (hT : 0 ≤ T)
    (P : C(Icc (0 : ℝ) T,C(I,E))) (b : Lp (Lp ℝ 2 μe) 2 (volume.restrict (Ioc 0 T))) :
    let τ := volume.restrict (Ioc 0 T)
    let R := cirUnitPriceBandRestriction (X := ℝ) j
    ‖bochnerBilinearMixed (continuousBandVectorMul (μ := μI) (X := E))
      (boundedBochnerTimePath hT P) (R.compLpL 2 τ b)‖ ≤ ‖P‖*(C_I*‖b‖) := by
  intro τ R
  have hR : ‖R.compLpL 2 τ‖ ≤ C_I :=
    (ContinuousLinearMap.norm_compLpL_le (p := 2) (μ := τ) R).trans (norm_cirUnitPriceBandRestriction_le j)
  exact (norm_mixedContinuousBandVectorMul_le (boundedBochnerTimePath hT P) (R.compLpL 2 τ b)).trans
    (mul_le_mul (norm_boundedBochnerTimePath_le hT P) ((R.compLpL 2 τ).le_of_opNorm_le hR b)
      (norm_nonneg (R.compLpL 2 τ b)) (norm_nonneg P))

end DufetelleMath.MathematicalFinance
