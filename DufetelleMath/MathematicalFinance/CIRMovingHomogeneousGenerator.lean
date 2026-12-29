/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingUntiltGenerator
import DufetelleMath.MathematicalFinance.CIRMovingFrozenForm

/-! Homogeneous physical generator identity for arbitrary conjugated inputs. -/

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

local notation "F[" t "]" => cirMovingFrozenForm hν hr j false s ξ d (R-L*t) m
local notation "Pot" => ((L/2) • P)

/-- Arbitrary homogeneous data can be tested using the signed balance
by subtracting the conjugated unit, including its time derivative. -/
theorem cirMovingHomogeneous_generator {b : ℝ} (hb : 1 < b) (hj : (j:ℝ) = 0)
    (hs : ContDiff ℝ 1 s.a) (hp : ContDiff ℝ 1 m.p) (hq : Continuous m.q)
    (hd : ∀ x, d.D x = (deriv s.a x + s.a x * (b * cirPriceBandScore 0 x) + s.a x) / 2)
    (hl : ∀ x, d.score x = cirMovingMarketScore b j x)
    {t : ℝ} (ha : 0 ≤ R-L*t) (hb' : R-L*t ≤ rate/4)
    (hc : Cov) (u : V) :
    IsCIRMovingBandGenerator hν hr (j:ℝ) ξ A C₀ (cirStationaryMassPriceProfile b)
      (T[R-L*t,ha] u) (((-F[t] u) + Pot u).comp T[R-L*t,ha]) := by
  let x := u - C[hb']
  let w := -F[t] u + Pot C[hb']
  have hu : C[hb'] + x = u := by unfold x; abel
  have he : IsCIRMovingFrozenBalance (ξ:=ξ) hν hr j false s d m t hb' x w := by
    intro v
    rw [hu]
    have hP : P C[hb'] v + P x v = P u v := by
      exact congrArg (fun l : V →L[ℝ] ℝ => l v) ((map_add P C[hb'] x).symm.trans (congrArg P hu))
    rw [show w v = -(F[t] u v) + L/2*P C[hb'] v from rfl,cirMovingFrozenForm_apply]
    have hA : (cirMovingLocalForm hν hr j false s ξ d (R-L*t) + Pot) u v =
        cirMovingLocalForm hν hr j false s ξ d (R-L*t) u v + L/2*P u v := rfl
    rw [hA,← hP]
    ring
  have hz : -F[t] u + Pot u = w + Pot x := by
    dsimp only [w,x]
    rw [map_sub]
    abel
  have hx := cirMovingUntilt_generator hν hr j s ξ d m hb hj hs hp hq hd hl ha hb' hc x
    (T[R-L*t,ha] x) w (((-F[t] u) + Pot u).comp T[R-L*t,ha]) he rfl
    (fun v => congrArg (fun l : V →L[ℝ] ℝ => l (T[R-L*t,ha] v)) hz)
  rw [← cirMovingUntilt_unit hν hr j ha hb',← map_add,hu] at hx
  exact hx

end DufetelleMath.MathematicalFinance
