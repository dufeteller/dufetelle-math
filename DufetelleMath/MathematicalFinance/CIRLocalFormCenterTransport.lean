/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRTimeGraphCenterMass
import DufetelleMath.MathematicalFinance.CIRTimeGraphCenterScore
import DufetelleMath.MathematicalFinance.CIRLinearizedSpatialForm

/-! Spatial weak form compatibility across localization centers. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 3200000

namespace DufetelleMath.MathematicalFinance

noncomputable local instance cirLocalCenterFormGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirLocalCenterFormGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

variable {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) (ξ j k : ℝ) (heavy : Bool)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)] [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate k heavy)]

local notation "ν₀" => lt_trans zero_lt_one hν
local notation "μj" => cirEnergyMeasure ν rate j heavy
local notation "μk" => cirEnergyMeasure ν rate k heavy
local notation "Vj" => (cirClosedEnergyGraph ν rate μj : Type)
local notation "Vk" => (cirClosedEnergyGraph ν rate μk : Type)
local notation "C[" m "," i "]" => cirClosedEnergyGraph_component ν rate m i
local notation "P" => cirClosedEnergyGraph_changeCenter ν₀ hr j k heavy
local notation "B" => cirEnergyGraph_changeCenterTestAdjoint hν hr j k heavy
local notation "W" => cirPriceShiftWeight j (k-j)
local notation "R" => cirClosedEnergyGraph_mulPrice hν hr j heavy W (contDiff_cirPriceShiftWeight j (k-j))
  (norm_cirPriceShiftWeight_le j (k-j)) (norm_deriv_cirPriceShiftWeight_le j (k-j))

/-- The order-zero pairings and both normalized flux-gradient pairings
 agree when the price test score is changed with the localization center. -/
theorem cirLocalSpatialForm_changeCenter_pairing
    (a₀ D₀ c₀ L₀ σ₀ q₀ : Lp ℝ ⊤ μj) (a₁ D₁ c₁ L₁ σ₁ q₁ : Lp ℝ ⊤ μk)
    (ha : a₀ =ᵐ[μj] a₁) (hD : D₀ =ᵐ[μj] D₁) (hc : c₀ =ᵐ[μj] c₁)
    (hσ : σ₀ =ᵐ[μj] σ₁) (hq : q₀ =ᵐ[μj] q₁)
    (hL : ∀ᵐ z ∂μj, L₀ z = L₁ z+cirPriceBandScore j z.1-cirPriceBandScore k z.1)
    (u : Vj) (v : Vk) :
    cirLocalSpatialForm hν hr ξ k heavy a₁ D₁ c₁ L₁ σ₁ q₁ (P u) v =
      cirLocalSpatialForm hν hr ξ j heavy a₀ D₀ c₀ L₀ σ₀ q₀ u (B v) := by
  let A := cirClosedEnergyGraph_changeCenter ν₀ hr k j heavy
  let w := A v
  have hAC := Measure.absolutelyContinuous_of_le_smul (cirEnergyMeasure_center_le ν₀ hr k j heavy)
  have huv (i : Fin 3) : C[μk,i] (P u) =ᵐ[μj] C[μj,i] u :=
    hAC.ae_eq (cirClosedEnergyGraph_changeCenter_component_ae ν₀ hr j k heavy i u)
  have hvw (i : Fin 3) : C[μj,i] w =ᵐ[μj] C[μk,i] v :=
    cirClosedEnergyGraph_changeCenter_component_ae ν₀ hr k j heavy i v
  let F₀ := cirLocalHorizontalFlux hν hr j heavy a₀ D₀ c₀ u
  let F₁ := cirLocalHorizontalFlux hν hr k heavy a₁ D₁ c₁ (P u)
  have hF : F₀ =ᵐ[μj] F₁ := by
    filter_upwards [cirLocalHorizontalFlux_ae hν hr j heavy a₀ D₀ c₀ u,
      hAC.ae_eq (cirLocalHorizontalFlux_ae hν hr k heavy a₁ D₁ c₁ (P u)),
      huv 0,huv 1,huv 2,ha,hD,hc] with z h₀ h₁ hs hx hy ha' hd' hc'
    change F₀ z = _ at h₀
    change F₁ z = _ at h₁
    rw [h₀,h₁,hs,hx,hy,ha',hd',hc']
  let m (z : ℝ × ℝ) := Real.sqrt (rate*z.2/ν)
  let d (z : ℝ × ℝ) := Real.sqrt z.2
  let mulTest := cirClosedEnergyGraph_mulPrice_component_ae hν hr j heavy W
    (contDiff_cirPriceShiftWeight j (k-j)) (norm_cirPriceShiftWeight_le j (k-j))
    (norm_deriv_cirPriceShiftWeight_le j (k-j)) w
  have hs : C[μj,0] (B v) =ᵐ[μj] fun z => W z.1*C[μk,0] v z := by
    filter_upwards [mulTest 0,hvw 0] with z h₀ h₁
    change C[μj,0] (B v) z = W z.1*C[μj,0] w z at h₀
    exact h₀.trans (congrArg (W z.1 * ·) h₁)
  have hy : C[μj,2] (B v) =ᵐ[μj] fun z => W z.1*C[μk,2] v z := by
    filter_upwards [mulTest 2,hvw 2] with z h₀ h₁
    change C[μj,2] (B v) z = W z.1*C[μj,2] w z at h₀
    exact h₀.trans (congrArg (W z.1 * ·) h₁)
  have hx : ∀ᵐ z ∂μj, C[μj,1] (B v) z+L₀ z*m z*C[μj,0] (B v) z =
      W z.1*(C[μk,1] v z+L₁ z*m z*C[μk,0] v z) := by
    filter_upwards [mulTest 1,hvw 1,hvw 0,hs,hL] with z ht hx hs₀ hs₁ hL'
    change C[μj,1] (B v) z = W z.1*C[μj,1] w z+deriv W z.1*m z*C[μj,0] w z at ht
    rw [ht,hx,hs₀,hs₁,hL']
    have he := cirChangeCenter_testDerivative j k z.1 (cirPriceBandScore k z.1-L₁ z) (m z*C[μk,0] v z) (C[μk,1] v z)
    dsimp only at he
    linarith only [he]
  rw [cirLocalSpatialForm_integral,cirLocalSpatialForm_integral]
  rw [cirEnergy_integral_changeCenter ν₀ hr j k heavy,cirEnergy_integral_changeCenter ν₀ hr j k heavy]
  apply congrArg₂ (·+·)
  · apply integral_congr_ae
    filter_upwards [hF,huv 2,hx,hy,hs,hσ] with z hF' huY hx' hy' hs' hσ'
    change W z.1*(F₁ z*(C[μk,1] v z+L₁ z*m z*C[μk,0] v z)+
      (ξ^2/2*C[μk,2] (P u) z)*(C[μk,2] v z+σ₁ z*d z*C[μk,0] v z)) =
        F₀ z*(C[μj,1] (B v) z+L₀ z*m z*C[μj,0] (B v) z)+
        (ξ^2/2*C[μj,2] u z)*(C[μj,2] (B v) z+σ₀ z*d z*C[μj,0] (B v) z)
    rw [hF',huY,hx',hy',hs',hσ']
    ring
  · apply integral_congr_ae
    filter_upwards [huv 0,hs,hq] with z huS hvS hq'
    rw [huS,hvS,hq']
    ring

end DufetelleMath.MathematicalFinance
