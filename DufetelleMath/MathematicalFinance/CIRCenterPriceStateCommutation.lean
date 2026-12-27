/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPriceCenterEquivalence
import DufetelleMath.MathematicalFinance.CIRPriceShiftGraph

/-! Horizontal translation of the closed jet commutes with changing its price center. -/

open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace DufetelleMath.MathematicalFinance

/-- The order of horizontal translation and reweighting does not change
the physical state or either weak gradient. -/
theorem cirClosedEnergyGraph_changeCenter_comp_priceShift {ν rate : ℝ}
    (hν : 0 < ν) (hr : 0 < rate) (j k d : ℝ) (heavy : Bool)
    [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]
    [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate k heavy)] :
    let A := cirClosedEnergyGraph_changeCenter hν hr j k heavy
    let Sj := cirClosedEnergyGraph_priceShift hν hr j d heavy
    let Sk := cirClosedEnergyGraph_priceShift hν hr k d heavy
    A.comp Sj = Sk.comp A := by
  intro A Sj Sk
  ext u : 1
  apply Subtype.ext
  apply Lp.ext
  let μj := cirEnergyMeasure ν rate j heavy
  let μk := cirEnergyMeasure ν rate k heavy
  let W (z : ℝ × ℝ) := (z.1+d,z.2)
  let C := cirEnergyMeasure_center_le hν hr j k heavy
  let _ : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  have hC : μk ≪ μj := Measure.absolutelyContinuous_of_le_smul C
  have hShift : Measure.map W μk ≪ μk := Measure.absolutelyContinuous_of_le_smul
    (cirEnergyMeasure_map_priceShift_le hν hr k d heavy)
  have hW : MeasurePreserving W μk (Measure.map W μk) := ⟨by fun_prop,rfl⟩
  have h₀ : (A (Sj u)).val =ᵐ[μk] (Sj u).val :=
    Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top C (Sj u).val
  have h₁ : (Sj u).val =ᵐ[μk] fun z => u.val (W z) :=
    hC.ae_eq (cirPriceShiftLp_ae hν hr j d heavy u.val)
  have h₂ : (Sk (A u)).val =ᵐ[μk] fun z => (A u).val (W z) :=
    cirPriceShiftLp_ae hν hr k d heavy (A u).val
  have h₃ : (A u).val =ᵐ[μk] u.val :=
    Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top C u.val
  exact h₀.trans (h₁.trans (h₂.trans (hW.quasiMeasurePreserving.ae_eq_comp (hShift.ae_eq h₃))).symm)

end DufetelleMath.MathematicalFinance
