/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPriceAdjointGraph
import DufetelleMath.MathematicalFinance.CIRPriceShiftCoefficients
import DufetelleMath.MathematicalFinance.CIRLinearizedSpatialForm

/-! Transformation of the CIR flux test coordinates under price shifts. -/

open Filter MeasureTheory
open scoped ENNReal

set_option autoImplicit false
set_option maxHeartbeats 1100000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.MeasureTheory

section

variable {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j h : ℝ) (heavy : Bool)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]

local notation "μ" => cirEnergyMeasure ν rate j heavy
local notation "V" => (cirClosedEnergyGraph ν rate μ : Type)
local notation "B" => (Lp ℝ ⊤ μ : Type)

/-- The price adjoint multiplies every translated coordinate by the
density ratio and adds its product-rule term to the price derivative. -/
theorem cirClosedEnergyGraph_priceShiftAdjoint_component_ae (v : V) (i : Fin 3) :
    let S := cirClosedEnergyGraph_component ν rate μ 0
    let X := cirClosedEnergyGraph_component ν rate μ 1
    let Y := cirClosedEnergyGraph_component ν rate μ 2
    let r := cirPriceShiftWeight j h
    let s := cirPriceBandScore j
    cirClosedEnergyGraph_component ν rate μ i (cirClosedEnergyGraph_priceShiftAdjoint hν hr j h heavy v) =ᵐ[μ]
      fun z => (![r z.1*S v (z.1-h,z.2),
        r z.1*(X v (z.1-h,z.2)+(s (z.1-h)-s z.1)*Real.sqrt (rate*z.2/ν)*S v (z.1-h,z.2)),
        r z.1*Y v (z.1-h,z.2)] : Fin 3 → ℝ) i := by
  intro S X Y r s
  let hν₀ := lt_trans zero_lt_one hν
  let w := cirClosedEnergyGraph_priceShift hν₀ hr j (-h) heavy v
  have he := cirClosedEnergyGraph_mulPrice_component_ae hν hr j heavy (cirPriceShiftWeight j h)
    (contDiff_cirPriceShiftWeight j h) (norm_cirPriceShiftWeight_le j h)
    (norm_deriv_cirPriceShiftWeight_le j h) w i
  filter_upwards [he,cirClosedEnergyGraph_priceShift_component_ae hν₀ hr j (-h) heavy 0 v,
    cirClosedEnergyGraph_priceShift_component_ae hν₀ hr j (-h) heavy 1 v,
    cirClosedEnergyGraph_priceShift_component_ae hν₀ hr j (-h) heavy 2 v] with z ht hS hX hY
  change S w z = S v (z.1+ -h,z.2) at hS
  change X w z = X v (z.1+ -h,z.2) at hX
  change Y w z = Y v (z.1+ -h,z.2) at hY
  change cirClosedEnergyGraph_component ν rate μ i (cirClosedEnergyGraph_priceShiftAdjoint hν hr j h heavy v) z =
    (![r z.1*S w z,r z.1*X w z+deriv r z.1*Real.sqrt (rate*z.2/ν)*S w z,
      r z.1*Y w z] : Fin 3 → ℝ) i at ht
  have hd : deriv r z.1 = r z.1*(s (z.1-h)-s z.1) := (hasDerivAt_cirPriceShiftWeight j h z.1).deriv
  rw [ht,hS,hX,hY,← sub_eq_add_neg,hd]
  fin_cases i <;> simp [mul_add,mul_assoc]

/-- The normalized score of the translated equation in the price coordinate
includes the logarithmic difference of the localization weights. -/
noncomputable def cirPriceShiftTestScore (vertical : Bool) (b : B) : B :=
  cirPriceShiftCoefficient (lt_trans zero_lt_one hν) hr j h heavy b+
    (if vertical then 0 else cirPriceShiftScoreCorrection ν rate j h heavy)

omit [IsLocallyFiniteMeasure μ] in
theorem cirPriceShiftTestScore_back_ae (vertical : Bool) (b : B) :
    (fun z => cirPriceShiftTestScore hν hr j h heavy vertical b (z.1-h,z.2)) =ᵐ[μ]
      fun z => b z+(if vertical then 0 else cirPriceBandScore j (z.1-h)-cirPriceBandScore j z.1) := by
  let hν₀ := lt_trans zero_lt_one hν
  let p := cirPriceShiftCoefficient hν₀ hr j h heavy b
  let C := cirPriceShiftScoreCorrection ν rate j h heavy
  let q := quasiMeasurePreserving_cirPriceShift hν₀ hr j (-h) heavy
  have hb := cirPriceShiftCoefficient_back_ae hν₀ hr j h heavy b
  cases vertical
  · change (fun z => (p+C) (z.1-h,z.2)) =ᵐ[μ] _
    filter_upwards [hb,q.ae_eq_comp (Lp.coeFn_add p C),
      q.ae_eq_comp (cirPriceShiftScoreCorrection_ae (ν := ν) (rate := rate) j h heavy)] with z hz he hc
    change p (z.1-h,z.2) = b z at hz
    change (p+C) (z.1+ -h,z.2) = p (z.1+ -h,z.2)+C (z.1+ -h,z.2) at he
    change C (z.1+ -h,z.2) = cirPriceBandScore j (z.1+ -h)-cirPriceBandScore j (z.1+ -h+h) at hc
    rw [← sub_eq_add_neg] at he hc
    rw [he,hz,hc,sub_add_cancel]
    rfl
  · change (fun z => (p+0) (z.1-h,z.2)) =ᵐ[μ] _
    simpa only [add_zero,ite_true] using hb

/-- When the test scores are transformed, the corrected CIR coordinate
of the adjoint test is the opposite shift multiplied by the density ratio. -/
theorem cirEnergyFluxTestCoordinate_priceShiftAdjoint_ae (vertical : Bool) (b : B) (v : V) :
    let b' := cirPriceShiftTestScore hν hr j h heavy vertical b
    let W := cirClosedEnergyGraph_priceShiftAdjoint hν hr j h heavy
    let X := cirEnergyFluxTestCoordinate hν hr j heavy vertical (Lp.aestronglyMeasurable b) (ae_norm_le_Lp_top b)
    let Y := cirEnergyFluxTestCoordinate hν hr j heavy vertical (Lp.aestronglyMeasurable b') (ae_norm_le_Lp_top b')
    X (W v) =ᵐ[μ] fun z => cirPriceShiftWeight j h z.1*Y v (z.1-h,z.2) := by
  intro b' W X Y
  let q := quasiMeasurePreserving_cirPriceShift (lt_trans zero_lt_one hν) hr j (-h) heavy
  let i : Fin 3 := if vertical then 2 else 1
  let k (y : ℝ) := if vertical then Real.sqrt y else Real.sqrt (rate*y/ν)
  let S := cirClosedEnergyGraph_component ν rate μ 0
  let P := cirClosedEnergyGraph_component ν rate μ i
  let r := cirPriceShiftWeight j h
  let s := cirPriceBandScore j
  filter_upwards [cirEnergyFluxTestCoordinate_ae hν hr j heavy vertical
    (Lp.aestronglyMeasurable b) (ae_norm_le_Lp_top b) (W v),
    q.ae_eq_comp (cirEnergyFluxTestCoordinate_ae hν hr j heavy vertical
      (Lp.aestronglyMeasurable b') (ae_norm_le_Lp_top b') v),
    cirClosedEnergyGraph_priceShiftAdjoint_state_ae hν hr j h heavy v,
    cirClosedEnergyGraph_priceShiftAdjoint_component_ae hν hr j h heavy v i,
    cirPriceShiftTestScore_back_ae hν hr j h heavy vertical b] with z hx hy hS hP hb
  change X (W v) z = P (W v) z+b z*k z.2*S (W v) z at hx
  change Y v (z.1+ -h,z.2) = P v (z.1+ -h,z.2)+b' (z.1+ -h,z.2)*k z.2*S v (z.1+ -h,z.2) at hy
  change S (W v) z = r z.1*S v (z.1-h,z.2) at hS
  change b' (z.1-h,z.2) = b z+(if vertical then 0 else s (z.1-h)-s z.1) at hb
  rw [← sub_eq_add_neg] at hy
  rw [hx,hy,hS,hb,hP]
  cases vertical <;> simp [i,P,k,r,s] <;> ring

end

end DufetelleMath.MathematicalFinance
