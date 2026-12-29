/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingShiftTest
import DufetelleMath.MathematicalFinance.CIRMovingShiftMoments
import DufetelleMath.MathematicalFinance.CIRMovingPhysicalRankLoad

/-! Price covariance of the two physical rank moments in either target weight. -/
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance
open DufetelleMath.Analysis

attribute [local instance] cirMovingPrincipalFormGraphGroup cirMovingPrincipalFormGraphSpace

variable {ν rate a₀ a₁ r B : ℝ} (hν : 1 < ν) (hr : 0 < rate)
  (j : ℤ) (h : ℝ) (b : Bool) [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j:ℝ) b)]

local notation "ν₀" => zero_lt_one.trans hν
local notation "μ" => cirEnergyMeasure ν rate (j:ℝ) b
local notation "H" => (Lp ℝ 2 μ : Type)
local notation "V" => (cirClosedEnergyGraph ν rate μ : Type)
local notation "S" => cirClosedEnergyGraph_component ν rate μ 0
local notation "X" => cirClosedEnergyGraph_component ν rate μ 1
local notation "Y" => cirClosedEnergyGraph_component ν rate μ 2
local notation "M" => cirClosedEnergyGraph_hardyMul hν hr (j:ℝ) b false
local notation "P" => cirClosedEnergyGraph_priceShift ν₀ hr (j:ℝ) h b
local notation "Q" => cirClosedEnergyGraph_priceShiftAdjoint hν hr (j:ℝ) h b
local notation "D" => cirClosedEnergyGraph_priceShiftDual hν hr (j:ℝ) h b
local notation "L" => cirPriceShiftLp (E := ℝ) ν₀ hr (j:ℝ) h b
local notation "W" => cirPriceShiftWeight (j:ℝ) h
local notation "U[" d "]" => cirMovingPriceCorrection hν hr (j:ℝ) b d
local notation "Z" => cirMovingFactorCorrection hν hr (j:ℝ) b
local notation "G[" a "]" => cirMovingClosedVerticalGradient hν hr (j:ℝ) b a
local notation "co" => cirClosedEnergyGraph_priceShift_component_ae ν₀ hr (j:ℝ) h b
local notation "adj" => cirClosedEnergyGraph_priceShiftAdjoint_component_ae hν hr (j:ℝ) h b
local notation "ac" => quasiMeasurePreserving_cirPriceShift ν₀ hr (j:ℝ) h b

variable [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j:ℝ) false)]
  (s : CIRMovingSurfaceAt a₀ a₁ r) (d : CIRMovingDriftAt B) (α : ℝ) (hb : α ≤ rate/4)
local notation "μ₀" => cirEnergyMeasure ν rate (j:ℝ) false
local notation "V₀" => (cirClosedEnergyGraph ν rate μ₀ : Type)
local notation "S₀" => cirClosedEnergyGraph_component ν rate μ₀ 0
local notation "X₀" => cirClosedEnergyGraph_component ν rate μ₀ 1
local notation "P₀" => cirClosedEnergyGraph_priceShift ν₀ hr (j:ℝ) h false
local notation "A" => cirMovingRankObservation hν hr (j:ℝ) false 0 le_rfl
local notation "N" => cirMovingStateMoment hν hr (j:ℝ) false 0 le_rfl
local notation "R[" e "]" => cirMovingStateRankLift hν hr (j:ℝ) b e α hb
local notation "F[" a "," e "]" => cirMovingPhysicalRank hν hr (j:ℝ) b a e α hb
local notation "T[" a "," e "]" => cirMovingPhysicalRankLoad hν hr (j:ℝ) b a e α hb
local notation "fw" => cirMovingShift_forward hν hr (j:ℝ) h b

omit [IsLocallyFiniteMeasure μ] in
theorem cirMovingPhysicalRank_priceShift (u : V₀) :
    F[s.priceShift h,d.priceShift j h] (P₀ u) = L (F[s,d] u) := by
  let f := A (X₀ u)
  let f' := A (X₀ (P₀ u))
  let g := N (S₀ u)
  let g' := N (S₀ (P₀ u))
  have hc : α < rate := by linarith
  let l := cirMovingRankSection hν hr (j:ℝ) b α hc
  let a := s.halfMap μ (l f)
  let a' := (s.priceShift h).halfMap μ (l f')
  let e := d.priceShift j h
  have hf : ∀ᵐ z ∂μ, f' z.1 = f (z.1+h) := cirEnergyMeasure_ae_of_price ν rate (j:ℝ) b
    (p := fun x => f' x = f (x+h)) (cirMovingRankObservation_priceShift hν hr j h false u)
  have hg : ∀ᵐ z ∂μ, g' z.1 = g (z.1+h) := cirEnergyMeasure_ae_of_price ν rate (j:ℝ) b
    (p := fun x => g' x = g (x+h)) (cirMovingStateMoment_priceShift hν hr j h false u)
  apply Lp.ext
  refine Filter.EventuallyEq.trans ?_ (cirPriceShiftLp_ae ν₀ hr (j:ℝ) h b (F[s,d] u)).symm
  filter_upwards [fw (Lp.coeFn_add a (R[d] g)),Lp.coeFn_add a' (R[e] g'),
    fw (s.halfMap_ae μ (l f)),(s.priceShift h).halfMap_ae μ (l f'),
    fw (cirMovingRankSection_ae hν hr (j:ℝ) b α hc f),cirMovingRankSection_ae hν hr (j:ℝ) b α hc f',
    fw (cirMovingStateRankLift_ae hν hr (j:ℝ) b d α hb g),
    cirMovingStateRankLift_ae hν hr (j:ℝ) b e α hb g',hf,hg]
      with z h₀ h₁ a₀' a₁' e₀ e₁ p₀ p₁ hf' hg'
  change a (z.1+h,z.2) = _ at a₀'
  change a' z = _ at a₁'
  change l f (z.1+h,z.2) = _ at e₀
  change l f' z = _ at e₁
  change (a' + R[e] g' : H) z = (a + R[d] g : H) (z.1+h,z.2)
  rw [h₀,h₁,Pi.add_apply,Pi.add_apply,a₀',a₁',e₀,e₁,p₀,p₁,hf',hg']
  rfl

theorem cirMovingPhysicalRankLoad_priceShift (u : V₀) (v : V) :
    T[s,d] u (Q v) = T[s.priceShift h,d.priceShift j h] (P₀ u) v := by
  rw [cirMovingPhysicalRankLoad_apply,cirMovingPhysicalRankLoad_apply,cirMovingPhysicalRank_priceShift]
  exact cirMovingShift_inner hν hr (j:ℝ) h b _ _ _ (cirMovingShift_horizontal hν hr (j:ℝ) h b d v)

end DufetelleMath.MathematicalFinance
