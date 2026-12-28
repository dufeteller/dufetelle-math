/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPriceShiftCoefficients
import DufetelleMath.MathematicalFinance.CIRPriceShiftMoments
import DufetelleMath.MathematicalFinance.CIRLinearizedSpatialForm

/-! Price covariance of the local and rank-one corrected horizontal currents. -/

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

set_option autoImplicit false
set_option maxHeartbeats 1250000

namespace DufetelleMath.MathematicalFinance

section

variable {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j h : ℝ) (heavy : Bool)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]

local notation "μ" => cirEnergyMeasure ν rate j heavy
local notation "V" => (cirClosedEnergyGraph ν rate μ : Type)
local notation "B" => (Lp ℝ ⊤ μ : Type)
local notation "T" => cirClosedEnergyGraph_priceShift (lt_trans zero_lt_one hν) hr j h heavy
local notation "shift" => cirPriceShiftCoefficient (lt_trans zero_lt_one hν) hr j h heavy

/-- The local horizontal current commutes with price translation of all
three physical coefficients and the state. -/
theorem cirLocalHorizontalFlux_priceShift_ae (a D c : B) (u : V) :
    cirLocalHorizontalFlux hν hr j heavy (shift a) (shift D) (shift c) (T u) =ᵐ[μ]
      fun z => cirLocalHorizontalFlux hν hr j heavy a D c u (z.1+h,z.2) := by
  let hν₀ := lt_trans zero_lt_one hν
  let q := quasiMeasurePreserving_cirPriceShift hν₀ hr j h heavy
  let S := cirClosedEnergyGraph_component ν rate μ 0
  let X := cirClosedEnergyGraph_component ν rate μ 1
  let Y := cirClosedEnergyGraph_component ν rate μ 2
  let m (y : ℝ) := rate*y/ν
  let F := cirLocalHorizontalFlux hν hr j heavy a D c u
  let G := cirLocalHorizontalFlux hν hr j heavy (shift a) (shift D) (shift c) (T u)
  filter_upwards [cirLocalHorizontalFlux_ae hν hr j heavy (shift a) (shift D) (shift c) (T u),
    q.ae_eq_comp (cirLocalHorizontalFlux_ae hν hr j heavy a D c u),
    cirPriceShiftCoefficient_ae hν₀ hr j h heavy a,cirPriceShiftCoefficient_ae hν₀ hr j h heavy D,
    cirPriceShiftCoefficient_ae hν₀ hr j h heavy c,
    cirClosedEnergyGraph_priceShift_component_ae hν₀ hr j h heavy 0 u,
    cirClosedEnergyGraph_priceShift_component_ae hν₀ hr j h heavy 1 u,
    cirClosedEnergyGraph_priceShift_component_ae hν₀ hr j h heavy 2 u] with z hg hf ha hD hc hS hX hY
  let p := (z.1+h,z.2)
  change G z = shift a z/2*X (T u) z+shift c z/Real.sqrt (rate/ν)*Y (T u) z+
    (shift D z*m z.2+shift c z*(ν-rate*z.2))*S (T u) z/Real.sqrt (m z.2) at hg
  change F p = a p/2*X u p+c p/Real.sqrt (rate/ν)*Y u p+
    (D p*m z.2+c p*(ν-rate*z.2))*S u p/Real.sqrt (m z.2) at hf
  change S (T u) z = S u p at hS
  change X (T u) z = X u p at hX
  change Y (T u) z = Y u p at hY
  change G z = F p
  rw [hg,hf,ha,hD,hc,hS,hX,hY]

/-- The rank-one corrected physical current has the same translation
identity because the gamma moments translate in the price coordinate. -/
theorem cirLinearizedHorizontalFlux_priceShift_ae (a D c : B) (u : V) :
    cirLinearizedHorizontalFlux hν hr j heavy (shift a) (shift D) (shift c) (T u) =ᵐ[μ]
      fun z => cirLinearizedHorizontalFlux hν hr j heavy a D c u (z.1+h,z.2) := by
  let hν₀ := lt_trans zero_lt_one hν
  let q := quasiMeasurePreserving_cirPriceShift hν₀ hr j h heavy
  let S := cirClosedEnergyGraph_component ν rate μ 0
  let X := cirClosedEnergyGraph_component ν rate μ 1
  let Y := cirClosedEnergyGraph_component ν rate μ 2
  let m (y : ℝ) := rate*y/ν
  let F := cirLinearizedHorizontalFlux hν hr j heavy a D c u
  let G := cirLinearizedHorizontalFlux hν hr j heavy (shift a) (shift D) (shift c) (T u)
  let k := cirClosedEnergyFactorMoment hν hr j heavy (cirGammaFactorMoment_memLp hν hr).1 0
  let kx := cirClosedEnergyFactorMoment hν hr j heavy (cirGammaFactorMoment_memLp hν hr).2 1
  let w := volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight j)
  let η := (gammaMeasure ν rate).withDensity (ENNReal.ofReal ∘ (fun y => if heavy then 1+y else 1))
  have : IsProbabilityMeasure (gammaMeasure ν rate) := isProbabilityMeasure_gammaMeasure hν₀ hr
  have : IsLocallyFiniteMeasure η := IsLocallyFiniteMeasure.withDensity_ofReal
    (by cases heavy <;> simp <;> fun_prop)
  let p₀ : Measure.QuasiMeasurePreserving (Prod.fst : ℝ × ℝ → ℝ) μ w :=
    Measure.quasiMeasurePreserving_fst (ν := η)
  have hk := p₀.ae (cirClosedEnergyFactorMoment_priceShift_ae hν hr j h heavy
    (cirGammaFactorMoment_memLp hν hr).1 0 u)
  have hK := p₀.ae (cirClosedEnergyFactorMoment_priceShift_ae hν hr j h heavy
    (cirGammaFactorMoment_memLp hν hr).2 1 u)
  filter_upwards [cirLinearizedHorizontalFlux_ae hν hr j heavy (shift a) (shift D) (shift c) (T u),
    q.ae_eq_comp (cirLinearizedHorizontalFlux_ae hν hr j heavy a D c u),
    cirPriceShiftCoefficient_ae hν₀ hr j h heavy a,cirPriceShiftCoefficient_ae hν₀ hr j h heavy D,
    cirPriceShiftCoefficient_ae hν₀ hr j h heavy c,
    cirClosedEnergyGraph_priceShift_component_ae hν₀ hr j h heavy 0 u,
    cirClosedEnergyGraph_priceShift_component_ae hν₀ hr j h heavy 1 u,
    cirClosedEnergyGraph_priceShift_component_ae hν₀ hr j h heavy 2 u,hk,hK]
    with z hg hf ha hD hc hS hX hY hkz hKz
  let p := (z.1+h,z.2)
  let σ := Real.sqrt (m z.2)
  change G z = shift a z/2*(X (T u) z-σ*kx (T u) z.1)+shift c z/Real.sqrt (rate/ν)*Y (T u) z+
    ((shift D z*m z.2+shift c z*(ν-rate*z.2))*S (T u) z-
      (shift D z*m z.2+shift c z*(ν-rate*z.2)/2)*k (T u) z.1)/σ at hg
  change F p = a p/2*(X u p-σ*kx u p.1)+c p/Real.sqrt (rate/ν)*Y u p+
    ((D p*m z.2+c p*(ν-rate*z.2))*S u p-(D p*m z.2+c p*(ν-rate*z.2)/2)*k u p.1)/σ at hf
  change S (T u) z = S u p at hS
  change X (T u) z = X u p at hX
  change Y (T u) z = Y u p at hY
  change k (T u) z.1 = k u p.1 at hkz
  change kx (T u) z.1 = kx u p.1 at hKz
  change G z = F p
  rw [hg,hf,ha,hD,hc,hS,hX,hY,hkz,hKz]

end

end DufetelleMath.MathematicalFinance
