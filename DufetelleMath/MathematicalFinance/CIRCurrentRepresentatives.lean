/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRRankDataValues
import DufetelleMath.MathematicalFinance.CIRLocalDivergenceValues

/-! Transfer from scalar price representatives to the local current classes. -/

open Filter MeasureTheory
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

attribute [local instance] cirContinuousFormNormedGroup cirContinuousFormNormedSpace

variable {ν rate : ℝ} (j : ℝ)

local notation "μ" => cirEnergyMeasure ν rate j false
local notation "V" => (cirClosedEnergyGraph ν rate μ : Type)
local notation "H" => (Lp ℝ 2 μ : Type)
local notation "B" => (Lp ℝ ⊤ μ : Type)
local notation "S[" i "]" => cirClosedEnergyGraph_component ν rate μ i
local notation "P" => (ℝ → ℝ)
local notation "I" => IsCIRCurrentIncrement (ν := ν) (rate := rate) j

theorem IsCIRCurrentIncrement.of_representatives {a : ℝ} {q c d w w' p p' v v' r r' : P}
    {b e k l : B} (h : I a q c d w w' p p' b e k l)
    (hv : v =ᵐ[volume] w) (hv' : v' =ᵐ[volume] w')
    (hr : r =ᵐ[volume] p) (hr' : r' =ᵐ[volume] p') :
    I a q c d v v' r r' b e k l := by
  filter_upwards [h,cirEnergyMeasure_ae_of_price ν rate j false hv,
    cirEnergyMeasure_ae_of_price ν rate j false hv',
    cirEnergyMeasure_ae_of_price ν rate j false hr,
    cirEnergyMeasure_ae_of_price ν rate j false hr'] with z hz h₁ h₂ h₃ h₄
  rwa [h₁,h₂,h₃,h₄]

variable (hν : 1 < ν) (hr : 0 < rate) [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]

theorem IsCIRPureCurrent.center_pair (a : ℝ) (q c d w w' : P)
    (b e k l : B) (U : V) (f : H × H)
    (hf : IsCIRPureCurrent (ν := ν) (rate := rate) j a q c d w w' w w' f)
    (hcoeff : ∀ᵐ z ∂μ, b z = a ∧ e z = a/2*(1+q z.1) ∧ k z = c z.1 ∧ l z = d z.1)
    (h₀ : ∀ᵐ x ∂volume, w x = 1) (h₁ : ∀ᵐ x ∂volume, w' x = 0)
    (hU : ∀ᵐ z ∂μ, S[0] U z = 1) (hx : S[1] U = 0) :
    f = cirLocalDivergencePair hν hr j b e k l U := by
  have he := IsCIRPureCurrent.on_one j hf hU hx
  refine IsCIRProductCurrent.eq_pair hν hr j he ?_
  filter_upwards [hcoeff,cirEnergyMeasure_ae_of_price ν rate j false h₀,
    cirEnergyMeasure_ae_of_price ν rate j false h₁] with z h hw hw'
  simpa only [hw,hw',mul_one,mul_zero,add_zero,zero_add] using h

end DufetelleMath.MathematicalFinance
