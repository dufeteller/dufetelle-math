/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingRankRemainder
import DufetelleMath.MathematicalFinance.CIRMovingMixedPair
import DufetelleMath.MathematicalFinance.CIRMovingPricePair

/-! Weak identification of the physical rank load with the two fluxes at zero tilt. -/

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
variable {ν rate a₀ a₁ r B : ℝ} (hν : 1 < ν) (hr : 0 < rate)
  (j : ℤ) (s : CIRMovingSurfaceAt a₀ a₁ r) (ξ : ℝ) (d : CIRMovingDriftAt B) (α : ℝ)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j : ℝ) false)]
local notation "μe" => cirEnergyMeasure ν rate (j:ℝ) false
local notation "V" => (cirClosedEnergyGraph ν rate μe : Type)
local notation "H" => (Lp ℝ 2 μe : Type)
local notation "S" => cirClosedEnergyGraph_component ν rate μe 0
local notation "X" => cirClosedEnergyGraph_component ν rate μe 1
local notation "Y" => cirClosedEnergyGraph_component ν rate μe 2
local notation "G" => cirMovingClosedVerticalGradient hν hr (j : ℝ) false α
local notation "Z" => cirMovingClosedVerticalGradient hν hr (j : ℝ) false (-α)
local notation "U" => cirMovingPriceCorrection hν hr (j : ℝ) false d
local notation "F" => cirMovingLocalCurrent hν hr j false s ξ d α
local notation "P₀" => cirMovingFrozenPrice hν hr j false s d
local notation "P₁" => cirMovingFrozenValue hν hr j false s
local notation "δ" => Real.sqrt (rate/ν)
local notation "Cov" => (∀ x, d.c x / δ = s.ρ x * Real.sqrt (s.a x) * ξ)

local notation "R" => cirRankProfileLift hν hr (j:ℝ)
local notation "K" => cirClosedEnergyFactorMoment hν hr (j:ℝ) false (cirGammaFactorMoment_memLp hν hr).1 0
local notation "Kx" => cirClosedEnergyFactorMoment hν hr (j:ℝ) false (cirGammaFactorMoment_memLp hν hr).2 1
local notation "F₀" => cirMovingPhysicalRank hν hr (j:ℝ) false s d 0 (by linarith)
local notation "D[" h "]" => cirPivotInverseTilt hν (rate := rate) (j:ℝ) false α h
local notation "T[" h "]" => cirEnergyGraph_inverseTilt hν hr (j:ℝ) false α h

local notation "Price" => IsCIRMovingPriceFlux hν hr j s d
local notation "Mixed" => IsCIRMovingMixedFlux (ν:=ν) (rate:=rate) j d
local notation "G₀" => cirMovingClosedVerticalGradient hν hr (j:ℝ) false 0
local notation "Z₀" => cirMovingClosedVerticalGradient hν hr (j:ℝ) false (-(0:ℝ))
local notation "Lo[" h "]" => cirMovingPhysicalRankLoad hν hr (j:ℝ) false s d α h
local notation "Lo₀" => cirMovingRankLoad hν hr (j:ℝ) false s d 0 le_rfl (by linarith)

/-- The factor component of the rank source has the coefficient one half,
coming from the derivative of the square-root profile. -/
theorem cirMovingRankPair_zero {q : ℝ → ℝ} {Q : ℝ} (hq : Continuous q)
    (hl : ∀ x, d.score x = cirPriceBandScore (j:ℝ) x - q x) (hQ : ∀ x, |q x| ≤ Q)
    (u : V) (f g : H)
    (hf : Price (fun _ => 1) (R u) f)
    (hg : Mixed (fun _ => 1/2) q (R u) g) (v : V) :
    ⟪f,X v + U v⟫_ℝ + ⟪g,Y v⟫_ℝ = Lo₀ u v := by
  let p (_ : ℝ) : ℝ := 1/2
  have hp : ContDiff ℝ 1 p := contDiff_const
  have hpp (x : ℝ) : |p x| ≤ 1 ∧ |deriv p x| ≤ 1 := by unfold p; norm_num
  have hb := cirMovingCovarianceProduct_bound d hp hQ hpp
  have hg' : ⟪g,Z₀ v⟫_ℝ = ⟪F₀ u-P₀ (R u),X v + U v⟫_ℝ := by
    refine cirMovingMixedExchange_of_ae hν hr (j:ℝ) 0 le_rfl d (R u)
      (c := fun y => d.c y * p y) (d.smooth_c.mul hp) hq hl hb.choose_spec _ g
      (cirMovingRank_mixed_ae hν hr j s d u) ?_ v
    refine EventuallyEq.trans hg ?_
    exact ae_of_all _ fun z => by
      dsimp only
      rw [cirMovingCovarianceProduct_deriv (q:=q) d hp z.1]
  rw [neg_zero,cirMovingRank_slope_zero] at hg'
  have hf' : f = P₀ (R u) := by
    apply Lp.ext
    filter_upwards [hf] with z h
    simpa only [deriv_const,one_mul,zero_mul,add_zero] using h
  rw [hg',hf',← inner_add_left,add_sub_cancel,cirMovingRankLoad_apply,
    cirMovingPhysicalRank_zero]

end DufetelleMath.MathematicalFinance
