/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingFrozenForm

/-! Linearity of the spatial variation independently of the chosen increment bounds. -/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
namespace DufetelleMath.MathematicalFinance
open DufetelleMath.Analysis

open InnerProductSpace
set_option backward.isDefEq.respectTransparency false
attribute [local instance] cirMovingPrincipalFormGraphGroup cirMovingPrincipalFormGraphSpace
variable {ν rate a₀ a₁ r B : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℤ)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j:ℝ) false)]
  (s : CIRMovingSurfaceAt a₀ a₁ r) (ξ : ℝ) (d : CIRMovingDriftAt B) (α : ℝ)
local notation "μe" => cirEnergyMeasure ν rate (j:ℝ) false
local notation "V" => (cirClosedEnergyGraph ν rate μe : Type)
local notation "Y" => (V →L[ℝ] ℝ)
local notation "H" => (Lp ℝ 2 μe : Type)
local notation "X" => cirClosedEnergyGraph_component ν rate μe 1
local notation "U" => cirMovingPriceCorrection hν hr (j:ℝ) false d
local notation "I[" m "]" => cirMovingCurrentIncrement hν hr j false s ξ d α m
local notation "A[" m "]" => cirMovingFrozenForm hν hr j false s ξ d α m
variable {ε ε₁ ε₂ : ℝ}

/-- The nonconstant part of the frozen form depends only on the two
scalar fields. Their bounds are allowed to vary with the argument. -/
noncomputable def cirMovingFrozenVariation (m : CIRMovingIncrementAt ε) : V →L[ℝ] Y :=
  cirEnergyFluxForm I[m] 0 (X+U) 0

local notation "Var[" m "]" => cirMovingFrozenVariation hν hr j s ξ d α m

theorem cirMovingFrozenVariation_apply (m : CIRMovingIncrementAt ε) (u v : V) :
    Var[m] u v = ⟪I[m] u,X v + U v⟫_ℝ := by
  change ⟪I[m] u,X v + U v⟫_ℝ + ⟪(0:H),0⟫_ℝ = _
  rw [inner_zero_right,add_zero]

theorem cirMovingFrozenVariation_linear (m : CIRMovingIncrementAt ε)
    (m₁ : CIRMovingIncrementAt ε₁) (m₂ : CIRMovingIncrementAt ε₂) (c : ℝ)
    (hp : ∀ x, m.p x = m₁.p x + c * m₂.p x)
    (hd : ∀ x, deriv m.p x = deriv m₁.p x + c * deriv m₂.p x)
    (hq : ∀ x, m.q x = m₁.q x + c * m₂.q x) :
    Var[m] = Var[m₁] + c • Var[m₂] := by
  apply ContinuousLinearMap.ext
  intro u
  have he : I[m] u = I[m₁] u + c • I[m₂] u := by
    apply Lp.ext
    filter_upwards [cirMovingCurrentIncrement_ae hν hr j false s ξ d α m u,
      cirMovingCurrentIncrement_ae hν hr j false s ξ d α m₁ u,
      cirMovingCurrentIncrement_ae hν hr j false s ξ d α m₂ u,
      Lp.coeFn_add (I[m₁] u) (c • I[m₂] u),Lp.coeFn_smul c (I[m₂] u)]
      with z h h₁ h₂ ha hs
    rw [h,ha,Pi.add_apply,hs,Pi.smul_apply,smul_eq_mul,h₁,h₂,hp,hd,hq]
    ring
  apply ContinuousLinearMap.ext
  intro v
  change Var[m] u v = Var[m₁] u v + c * Var[m₂] u v
  rw [cirMovingFrozenVariation_apply,cirMovingFrozenVariation_apply,cirMovingFrozenVariation_apply,
    he,inner_add_left,real_inner_smul_left]

theorem cirMovingFrozenForm_congr (m : CIRMovingIncrementAt ε)
    (m₁ : CIRMovingIncrementAt ε₁) (hp : m.p = m₁.p) (hq : m.q = m₁.q) :
    A[m] = A[m₁] := by
  have e := cirMovingFrozenVariation_linear hν hr j s ξ d α m m₁ m₁ 0
    (by intro x; rw [hp,zero_mul,add_zero]) (by intro x; rw [hp,zero_mul,add_zero])
    (by intro x; rw [hq,zero_mul,add_zero])
  have e' : Var[m] = Var[m₁] := by
    refine e.trans ?_
    apply ContinuousLinearMap.ext
    intro u
    apply ContinuousLinearMap.ext
    intro v
    change Var[m₁] u v + 0 * Var[m₁] u v = Var[m₁] u v
    rw [zero_mul,add_zero]
  let E := cirMovingLocalForm hν hr j false s ξ d α
  let L := cirMovingCommonSpeed hν hr a₀ a₁ r B ξ
  let P := cirMovingTailPotential hν hr (j:ℝ) false
  exact congrArg (fun z : V →L[ℝ] Y => E + (L/2) • P + z) e'

end DufetelleMath.MathematicalFinance
