/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingFrozenForm
import DufetelleMath.MathematicalFinance.CIRMovingLightLocalBounds

/-! Continuity of each pairing in the full homogeneous light form with both increments. -/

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
variable {ν rate a₀ a₁ r B ξ T ε : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℤ)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j:ℝ) false)]
  (s : Icc (0:ℝ) T → CIRMovingSurfaceAt a₀ a₁ r)
  (d : Icc (0:ℝ) T → CIRMovingDriftAt B) (hT : 0 ≤ T)
  (hT' : T ≤ cirMovingCommonDuration hν hr a₀ a₁ r B ξ)
  (m : Icc (0:ℝ) T → CIRMovingIncrementAt ε)
local notation "Θ" => Icc (0:ℝ) T
local notation "μe" => cirEnergyMeasure ν rate (j:ℝ) false
local notation "V" => (cirClosedEnergyGraph ν rate μe : Type)
local notation "Y" => (V →L[ℝ] ℝ)
local notation "H" => (Lp ℝ 2 μe : Type)
local notation "S" => cirClosedEnergyGraph_component ν rate μe 0
local notation "X" => cirClosedEnergyGraph_component ν rate μe 1
local notation "R" => cirMovingPrincipalRadius hν hr a₀ a₁ r
local notation "L" => cirMovingCommonSpeed hν hr a₀ a₁ r B ξ
local notation "κ" => cirMovingPrincipalCoercivity ν rate a₀ r ξ
local notation "β" => cirMovingCommonMass hν hr a₀ a₁ r B ξ
local notation "α[" t "]" => R-L*((t):ℝ)
local notation "I[" t "]" => cirMovingCurrentIncrement hν hr j false (s t) ξ (d t) (α[t]) (m t)
local notation "A[" t "]" => cirMovingFrozenForm hν hr j false (s t) ξ (d t) (α[t]) (m t)
local notation "U[" t "]" => cirMovingPriceCorrection hν hr (j:ℝ) false (d t)

structure HasCIRMovingIncrementPath {T ε : ℝ} (m : Icc (0:ℝ) T → CIRMovingIncrementAt ε) : Prop where
  price : ∀ x, Continuous (fun t => (m t).p x)
  slope : ∀ x, Continuous (fun t => deriv (m t).p x)
  mixed : ∀ x, Continuous (fun t => (m t).q x)

local notation "M" => cirClosedEnergyGraph_hardyMul hν hr (j:ℝ) false false
local notation "V₀" => (Real.sqrt (rate/ν)) • M
local notation "P₀[" t "]" => cirMovingFrozenPrice hν hr j false (s t) (d t)
local notation "P₁[" t "]" => cirMovingFrozenValue hν hr j false (s t)
local notation "F[" t "]" => cirMovingLocalCurrent hν hr j false (s t) ξ (d t) (α[t])

theorem continuous_cirMovingCurrentIncrement (h : HasCIRMovingPricePath s d)
    (hm : HasCIRMovingIncrementPath m) (u : V) :
    Continuous (fun t => I[t] u) := by
  have hx := continuous_cirMovingHalfMap_apply μe h (continuous_const (y := X u))
  have hg := continuous_cirMovingClosedVerticalGradient hν hr (j : ℝ) false
    (α:=fun t : Θ => α[t]) (continuous_const.sub (continuous_const.mul continuous_subtype_val))
  have hc := continuous_cirMovingCrossMap_apply μe h ξ (hg.clm_apply (continuous_const (y := u)))
  have ht := continuous_cirMovingAffineDrift_apply hν hr (j:ℝ) false h u
  have hf : Continuous (fun t => F[t] u) := (hx.add hc).add ht
  have he := continuous_cirMovingPriceMap_apply μe (fun t => (d t).D)
    (fun t => (d t).smooth_D.continuous.measurable) (fun t => (d t).abs_D_le)
    h.drift (continuous_const (y := (V₀) u))
  have hu : Continuous (fun t => P₀[t] u) := hx.add he
  have hv : Continuous (fun t => P₁[t] u) :=
    continuous_cirMovingHalfMap_apply μe h (continuous_const (y := (V₀) u))
  have hp := continuous_cirMovingPriceMap_apply μe (fun t => (m t).p - (m t).q)
    (fun t => (m t).hp.sub (m t).hq) (fun t => (m t).diff_bound)
    (fun x => (hm.price x).sub (hm.mixed x)) hu
  have hd := continuous_cirMovingPriceMap_apply μe (fun t => deriv (m t).p)
    (fun t => (m t).hx) (fun t => (m t).x_bound) hm.slope hv
  have hq := continuous_cirMovingPriceMap_apply μe (fun t => (m t).q)
    (fun t => (m t).hq) (fun t => (m t).q_bound) hm.mixed hf
  exact (hp.add hd).add hq

include hT hT' in
theorem continuous_cirMovingFrozenForm_pair (h : HasCIRMovingPricePath s d)
    (hm : HasCIRMovingIncrementPath m) (u v : V) :
    Continuous (fun t => A[t] u v) := by
  have he := continuous_cirMovingLightLocalPath_apply hν hr j s d hT hT' h u
  have hi := continuous_cirMovingCurrentIncrement (ξ:=ξ) hν hr j s d m h hm u
  have hc := continuous_cirMovingPriceCorrection hν hr (j:ℝ) false h ⟨0,le_rfl,hT⟩
  exact ((he.clm_apply (continuous_const (y:=v))).add
    (hi.inner (𝕜 := ℝ) ((continuous_const (y:=X v)).add (hc.clm_apply (continuous_const (y:=v)))))).congr
      fun t => (cirMovingFrozenForm_apply hν hr j false (s t) ξ (d t) (α[t]) (m t) u v).symm

end DufetelleMath.MathematicalFinance
