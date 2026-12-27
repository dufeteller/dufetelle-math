/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRCenteredProbabilityDensity
import DufetelleMath.MathematicalFinance.CIRCenteredTimeEnergy
import Mathlib.MeasureTheory.Integral.Prod

/-! A nonnegative relative state in the closed centered CIR graph defines a probability law. -/

open Filter MeasureTheory ProbabilityTheory

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1500000

namespace DufetelleMath.MathematicalFinance

/-- The nonnegative relative density of a zero-gamma-marginal state
has the prescribed reference price law. The price law may be any
probability measure absolutely continuous with respect to the band. -/
theorem exists_cirCenteredEnergyGraph_probability {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate)
    (j : ℝ) (heavy : Bool) [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]
    (Q : Measure ℝ) [IsProbabilityMeasure Q]
    (hQ : Q ≪ volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight j))
    (u : cirCenteredGraphSubmodule hν hr j heavy)
    (hpos : ∀ᵐ z ∂cirEnergyMeasure ν rate j heavy, 0 ≤
      1+cirClosedEnergyGraph_component ν rate (cirEnergyMeasure ν rate j heavy) 0 u.val z) :
    ∃ f : ℝ × ℝ → ℝ, Measurable f ∧
      f =ᵐ[cirEnergyMeasure ν rate j heavy]
        cirClosedEnergyGraph_component ν rate (cirEnergyMeasure ν rate j heavy) 0 u.val ∧
      let ρ := (Q.prod (gammaMeasure ν rate)).withDensity (fun z => ENNReal.ofReal (1+f z))
      ρ.map Prod.fst = Q ∧ IsProbabilityMeasure ρ := by
  let μe := cirEnergyMeasure ν rate j heavy
  let γ := gammaMeasure ν rate
  let w := volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight j)
  let state := cirClosedEnergyGraph_component ν rate μe 0 u.val
  let _ : IsProbabilityMeasure γ := isProbabilityMeasure_gammaMeasure (lt_trans zero_lt_one hν) hr
  let _ : IsLocallyFiniteMeasure w := IsLocallyFiniteMeasure.withDensity_ofReal (by unfold cirPriceBandWeight; fun_prop)
  let f := (Lp.aestronglyMeasurable state).mk state
  have hm : StronglyMeasurable f := (Lp.aestronglyMeasurable state).stronglyMeasurable_mk
  have hrep : state =ᵐ[μe] f := (Lp.aestronglyMeasurable state).ae_eq_mk
  have hAC : w.prod γ ≪ μe := Measure.absolutelyContinuous_of_le (cirLightMeasure_le hν hr j heavy)
  have hp : ∀ᵐ z ∂Q.prod γ, 0 ≤ 1+f z := by
    refine ((hQ.prod (Measure.AbsolutelyContinuous.rfl : γ ≪ γ)).trans hAC).ae_le ?_
    filter_upwards [hpos,hrep] with z hz hrepr
    change state z = f z at hrepr
    rwa [← hrepr]
  have hi : Integrable (fun z => f z ^ 2) (w.prod γ) :=
    ((Lp.memLp state).ae_eq hrep).integrable_sq.mono_measure (cirLightMeasure_le hν hr j heavy)
  have hI : ∀ᵐ x ∂w, Integrable (fun y => f (x,y)) γ := by
    filter_upwards [hi.prod_right_ae] with x hx
    have hMeas : Measurable (fun y => f (x,y)) := hm.measurable.comp measurable_prodMk_left
    have hh := (memLp_two_iff_integrable_sq hMeas.aestronglyMeasurable).mpr hx
    exact hh.integrable (by norm_num)
  have hM : cirClosedEnergyMarginal hν hr j heavy u.val = 0 := u.property
  have hC : ∀ᵐ x ∂w, (∫ y, f (x,y) ∂γ) = 0 := by
    have hz := cirClosedEnergyMarginal_ae hν hr j heavy u.val
    rw [hM] at hz
    filter_upwards [hz,Lp.coeFn_zero ℝ 2 w,Measure.ae_ae_of_ae_prod (hAC.ae_eq hrep)]
      with x hx hzero hR
    change (0 : Lp ℝ 2 w) x = ∫ y, state (x,y) ∂γ at hx
    rw [← integral_congr_ae hR,← hx,hzero]
    rfl
  have hcenter := hQ.ae_le (hI.and hC)
  exact ⟨f,hm.measurable,hrep.symm,
    cirCenteredRelativeDensity_priceMarginal (lt_trans zero_lt_one hν) hr Q f hm.measurable hp hcenter⟩

end DufetelleMath.MathematicalFinance
