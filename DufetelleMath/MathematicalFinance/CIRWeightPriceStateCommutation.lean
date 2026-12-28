/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPriceShiftGraph
import DufetelleMath.MathematicalFinance.CIREnergyWeightRestriction

/-! Horizontal translation of the closed jet commutes with restriction of the factor weight. -/

open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace DufetelleMath.MathematicalFinance

/-- The state and weighted derivatives can be translated before or after
restriction from the heavy to the light measure. -/
theorem cirClosedEnergyGraph_restrictHeavy_comp_priceShift {ν rate : ℝ}
    (hν : 0 < ν) (hr : 0 < rate) (j d : ℝ)
    [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]
    [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j true)]
    (hμ : cirEnergyMeasure ν rate j false ≤ (1 : ℝ≥0∞) • cirEnergyMeasure ν rate j true) :
    let A := cirClosedEnergyGraph_restrictMeasure ν rate ENNReal.one_ne_top hμ
    let Sl := cirClosedEnergyGraph_priceShift hν hr j d false
    let Sh := cirClosedEnergyGraph_priceShift hν hr j d true
    A.comp Sh = Sl.comp A := by
  intro A Sl Sh
  ext u : 1
  apply Subtype.ext
  apply Lp.ext
  let μl := cirEnergyMeasure ν rate j false
  let μh := cirEnergyMeasure ν rate j true
  let W (z : ℝ × ℝ) := (z.1+d,z.2)
  have hC : μl ≪ μh := Measure.absolutelyContinuous_of_le_smul hμ
  have hShift : Measure.map W μl ≪ μl := Measure.absolutelyContinuous_of_le_smul
    (cirEnergyMeasure_map_priceShift_le hν hr j d false)
  have hW : MeasurePreserving W μl (Measure.map W μl) := ⟨by fun_prop,rfl⟩
  have h₀ : (A (Sh u)).val =ᵐ[μl] (Sh u).val :=
    Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.one_ne_top hμ (Sh u).val
  have h₁ : (Sh u).val =ᵐ[μl] fun z => u.val (W z) :=
    hC.ae_eq (cirPriceShiftLp_ae hν hr j d true u.val)
  have h₂ : (Sl (A u)).val =ᵐ[μl] fun z => (A u).val (W z) :=
    cirPriceShiftLp_ae hν hr j d false (A u).val
  have h₃ : (A u).val =ᵐ[μl] u.val :=
    Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.one_ne_top hμ u.val
  exact h₀.trans (h₁.trans (h₂.trans (hW.quasiMeasurePreserving.ae_eq_comp (hShift.ae_eq h₃))).symm)

end DufetelleMath.MathematicalFinance
