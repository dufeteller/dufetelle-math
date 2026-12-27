/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRUnitPriceBandRestriction
import Foundations.Analysis.BochnerBilinearMixed

/-! Read the physical field in the unit-band spatial and time-price restrictions. -/

open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace DufetelleMath.MathematicalFinance

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The quotient representative of a weighted price class is preserved on the unweighted band. -/
theorem cirUnitPriceBandRestriction_ae (j : ℝ)
    (u : Lp X 2 (volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight j))) :
    cirUnitPriceBandRestriction j u =ᵐ[volume.comap (Subtype.val : Icc j (j+1) → ℝ)] fun x => u x := by
  let ν := volume.restrict (Icc j (j+1))
  let R := Lp.LpToLpOfMeasureLeSMul (E := X) (p := 2) ENNReal.ofReal_ne_top (cirUnitPriceBandMeasure_le j)
  let h := measurePreserving_subtype_coe (μa := (volume : Measure ℝ)) (s := Icc j (j+1)) measurableSet_Icc
  have hR : R u =ᵐ[ν] u := Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top (cirUnitPriceBandMeasure_le j) u
  exact (Lp.coeFn_compMeasurePreserving (R u) h).trans (h.quasiMeasurePreserving.ae_eq_comp hR)

/-- Time lifting of the band restriction preserves the field at common almost-everywhere dates. -/
theorem cirUnitPriceBandRestriction_bochner_ae {Time : Type*} [MeasurableSpace Time]
    {τ : Measure Time} {p : ℝ≥0∞} [Fact (1 ≤ p)] (j : ℝ)
    (u : Lp (Lp X 2 (volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight j))) p τ) :
    ∀ᵐ t ∂τ, (cirUnitPriceBandRestriction j).compLpL p τ u t =ᵐ[volume.comap (Subtype.val : Icc j (j+1) → ℝ)]
      fun x => u t x := by
  filter_upwards [(cirUnitPriceBandRestriction (X := X) j).coeFn_compLpL u] with t ht
  rw [ht]
  exact cirUnitPriceBandRestriction_ae j (u t)

end DufetelleMath.MathematicalFinance
