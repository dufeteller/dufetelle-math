/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingFrozenProfile
import DufetelleMath.MathematicalFinance.CIRMovingBandGenerator
import DufetelleMath.MathematicalFinance.CIRMovingMarketCoefficients

/-! The equation after removing the exponential tilt uses the physical variance and mixed coefficient. -/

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
  (j : ℤ) (s : CIRMovingSurfaceAt a₀ a₁ r) (ξ : ℝ) (d : CIRMovingDriftAt B)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j : ℝ) false)]
local notation "μe" => cirEnergyMeasure ν rate (j:ℝ) false
local notation "V" => (cirClosedEnergyGraph ν rate μe : Type)
local notation "H" => (Lp ℝ 2 μe : Type)
local notation "S" => cirClosedEnergyGraph_component ν rate μe 0
local notation "X" => cirClosedEnergyGraph_component ν rate μe 1
local notation "Y" => cirClosedEnergyGraph_component ν rate μe 2
local notation "U" => cirMovingPriceCorrection hν hr (j : ℝ) false d
local notation "P₀" => cirMovingFrozenPrice hν hr j false s d
local notation "P₁" => cirMovingFrozenValue hν hr j false s
local notation "δ" => Real.sqrt (rate/ν)
local notation "Cov" => (∀ x, d.c x / δ = s.ρ x * Real.sqrt (s.a x) * ξ)

variable {ε : ℝ} (m : CIRMovingIncrementAt ε)
local notation "R" => cirMovingPrincipalRadius hν hr a₀ a₁ r
local notation "L" => cirMovingCommonSpeed hν hr a₀ a₁ r B ξ
local notation "P" => cirMovingTailPotential hν hr (j:ℝ) false
local notation "C[" h "]" => cirMovingReferenceGraph hν hr (j:ℝ) false h
local notation "U₀" => C[show (0:ℝ) ≤ rate/4 by positivity]
local notation "M" => (Lp ℝ ⊤ μe : Type)
local notation "T[" a "," h "]" => cirEnergyGraph_inverseTilt hν hr (j:ℝ) false a h

local notation "A" => fun x => s.a x * (1 + m.p x)
local notation "C₀" => fun x => d.c x * (1 + m.q x)

/-- In the central band the frozen coefficients satisfy the exact
generator identities, with the derivative of the perturbed variance. -/
theorem cirMovingUntilt_generator {b : ℝ} (hb : 1 < b) (hj : (j:ℝ) = 0)
    (hs : ContDiff ℝ 1 s.a) (hp : ContDiff ℝ 1 m.p) (hq : Continuous m.q)
    (hd : ∀ x, d.D x = (deriv s.a x + s.a x * (b * cirPriceBandScore 0 x) + s.a x) / 2)
    (hl : ∀ x, d.score x = cirMovingMarketScore b j x)
    {t : ℝ} (ha : 0 ≤ R-L*t) (hb' : R-L*t ≤ rate/4)
    (hc : Cov) (x y : V) (w z : V →L[ℝ] ℝ)
    (he : IsCIRMovingFrozenBalance (ξ:=ξ) hν hr j false s d m t hb' x w)
    (hy : y = T[R-L*t,ha] x)
    (hz : ∀ v, z v = (w + ((L/2) • P) x) (T[R-L*t,ha] v)) :
    IsCIRMovingBandGenerator hν hr (j:ℝ) ξ A C₀ (cirStationaryMassPriceProfile b) (U₀+y) z := by
  obtain ⟨a,k,c,l,h⟩ := exists_cirMovingFrozenProfile (ν:=ν) (rate:=rate) j s d m
  have heq := cirMovingUntilt_balance hν hr j s ξ d m ha hb' hc a k c l h x y w z he hy hz
  refine ⟨hs.mul (contDiff_const.add hp),d.smooth_c.continuous.mul (continuous_const.add hq),
    fun u => b * cirPriceBandScore 0 u,a,k,c,l,?_,heq⟩
  have hA (u : ℝ) : deriv A u = deriv s.a u * (1+m.p u) + s.a u * deriv m.p u :=
    ((hs.differentiable one_ne_zero u).hasDerivAt.mul
      ((hp.differentiable one_ne_zero u).hasDerivAt.const_add 1)).deriv
  filter_upwards [h] with p h₀
  refine ⟨h₀.1,h₀.2.1.trans ?_,h₀.2.2.1,h₀.2.2.2.trans (hl p.1),?_⟩
  · rw [hA,hd]
    ring
  · have hm := deriv_cirStationaryMassPriceProfile hb.le (⟨0,le_rfl,le_rfl⟩ : Icc (0:ℝ) 0) p.1
    rw [cirStationaryOperatorPriceScorePath_apply hb.le,← hj,← cirMovingMarketScore_eq hb] at hm
    rw [h₀.2.2.2,hl]
    exact hm

end DufetelleMath.MathematicalFinance
