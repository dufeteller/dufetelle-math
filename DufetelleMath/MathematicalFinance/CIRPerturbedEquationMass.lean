/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPerturbedGeneratorEquation
import DufetelleMath.MathematicalFinance.CIRPivotMassBalance
import DufetelleMath.MathematicalFinance.CIRLightFluxEquation

/-! The three additional currents vanish on the moving mass test. -/

open Filter MeasureTheory InnerProductSpace Set
open scoped ENNReal RealInnerProductSpace ContDiff

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis DufetelleMath.MeasureTheory

attribute [local instance] cirJointDirectionGroup cirJointDirectionSpace

attribute [local instance] cirUniformRankedHeavyGraphGroup cirUniformRankedHeavyGraphSpace

variable {ν rate T : ℝ} {s : ℕ} (hν : 1 < ν) (hr : 0 < rate) (hT : 0 < T)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate 0 false)]

local notation "μ" => cirEnergyMeasure ν rate 0 false
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "Θ" => Icc (0 : ℝ) T
local notation "V" => (cirClosedEnergyGraph ν rate μ : Type)
local notation "H" => (Lp ℝ 2 μ : Type)
local notation "B" => (Lp ℝ ⊤ μ : Type)
local notation "S[" i "]" => cirClosedEnergyGraph_component ν rate μ i
local notation "G" => cirPhysicalJetTimeGraph ν rate 0 T false
local notation "Z" => (ℝ × ℝ)
local notation "Tr[" g "]" => zeroTracePivotTrace hT.le S[0] g

local notation "Dir" => (cirJointVarianceDirections T s : Type)
local notation "Param" => (cirFactorDirections T × Dir × Dir)
local notation "I" => (Θ × ℝ)
local notation "W[" w "," t "]" => (fun x : ℝ => 1+(w) ((t),x))
local notation "R[" l "]" => cirPhysicalFluxPairSource hν hr 0 false l 0
local notation "cl[" t "]" => clampTimeInterval hT.le t

/-- No sign, normalization or centering condition is required of the density. -/
theorem IsCIRPerturbedEquationAt.mass {a ξ : ℝ} {c : ℝ → ℝ → ℝ} {w p : I → ℝ}
    {e : Param} {t : Θ} {F d : ℝ → ℝ} {u : V} {du : V →L[ℝ] ℝ}
    (h : IsCIRPerturbedEquationAt hν hr hT a ξ c w p e t F d u du)
    (b : V) (hb : ∀ᵐ z ∂μ, S[0] b z = F z.1)
    (hx : ∀ᵐ z ∂μ, S[1] b z = deriv F z.1 * Real.sqrt (rate*z.2/ν)) (hy : S[2] b = 0) :
    ∃ v : H, (∀ᵐ z ∂μ, v z = d z.1) ∧ ⟪S[0] u, v⟫_ℝ = - du b := by
  obtain ⟨_,_,_,q,L,f,hL,_,he⟩ := h
  have hz : R[L] f b = 0 := by
    refine (cirPhysicalFluxPairSource_light_integral hν hr 0 L f b).trans ?_
    apply integral_eq_zero_of_ae
    have hy' : S[2] b =ᵐ[μ] (0 : Z → ℝ) := hy ▸ Lp.coeFn_zero ℝ 2 μ
    filter_upwards [hb,hx,hy',hL] with z h₀ h₁ h₂ h₃
    rw [h₁,h₃.2,h₀,h₂,Pi.zero_apply]
    ring
  obtain ⟨v,hv,hm⟩ := IsCIRGeneratorEquationAt.mass hν hr he b hb hx hy
  refine ⟨v,hv,hm.trans ?_⟩
  rw [add_apply,hz,add_zero]

end DufetelleMath.MathematicalFinance
