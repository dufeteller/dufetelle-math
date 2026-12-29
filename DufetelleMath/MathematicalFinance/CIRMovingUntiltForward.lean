/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingUntiltGenerator
import DufetelleMath.MathematicalFinance.CIRMovingBandForward
import DufetelleMath.MathematicalFinance.CIRMovingUntiltNonneg

/-! Central forward probability law of a nonnegative light solution after removing the exponential tilt. -/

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
variable {ν rate T a₀ a₁ r B ξ : ℝ} (hν : 1 < ν) (hr : 0 < rate)
  (j : ℤ)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j:ℝ) false)]
  (s : Icc (0:ℝ) T → CIRMovingSurfaceAt a₀ a₁ r) (d : Icc (0:ℝ) T → CIRMovingDriftAt B)
  (hT : 0 < T) (hT' : T ≤ cirMovingCommonDuration hν hr a₀ a₁ r B ξ)
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "Θ" => Icc (0:ℝ) T
local notation "π₀" => projIcc 0 T hT.le
local notation "μe" => cirEnergyMeasure ν rate (j:ℝ) false
local notation "V" => (cirClosedEnergyGraph ν rate μe : Type)
local notation "Y" => (V →L[ℝ] ℝ)
local notation "H" => (Lp ℝ 2 μe : Type)
local notation "S" => cirClosedEnergyGraph_component ν rate μe 0
local notation "X" => cirClosedEnergyGraph_component ν rate μe 1
local notation "J" => hilbertPivotMass S
local notation "G" => zeroTraceTimeGraph (μ:=τ) J 0
local notation "R" => cirMovingPrincipalRadius hν hr a₀ a₁ r
local notation "L" => cirMovingCommonSpeed hν hr a₀ a₁ r B ξ
local notation "P" => cirMovingTailPotential hν hr (j:ℝ) false

local notation "D" => cirMovingTestPath hν hr j s hT'
local notation "α[" t "]" => R-L*(t:ℝ)
local notation "ha[" t "]" => (cirMovingCommonTilt_range (ξ:=ξ) (B:=B) hν hr (s t)
  (t).2.1 ((t).2.2.trans hT')).1.le
local notation "D₀[" t "]" => cirPivotInverseTilt hν (rate:=rate) (j:ℝ) false α[t] ha[t]
local notation "C" => (L/2) • P
local notation "Tr[" g "]" => zeroTracePivotTrace hT.le S g

variable {ε : ℝ} (m : ℝ → CIRMovingIncrementAt ε)
local notation "U₀" => cirMovingReferenceGraph hν hr (j:ℝ) false (show (0:ℝ) ≤ rate/4 by positivity)
local notation "A[" t "]" => fun x => (s (π₀ t)).a x * (1+(m t).p x)
local notation "C₀[" t "]" => fun x => (d (π₀ t)).c x * (1+(m t).q x)
local notation "Eqn[" t "," hb "," g "]" => IsCIRMovingFrozenBalance (ξ:=ξ) hν hr j false
  (s (π₀ t)) (d (π₀ t)) (m t) (π₀ t).val hb ((g).val.1 t) ((g).val.2 t)
local notation "Law[" b "," g "]" => (fun t : Θ =>
  (cirPriceGammaLaw ν rate (cirStationaryPriceDensity b)).withDensity
    (fun z => ENNReal.ofReal (1 + D₀[t] (Tr[g] t) z)))

/-- The nonnegative central light solution, after undoing the affine
tilt, satisfies the physical forward equation on every date. -/
def HasCIRMovingUntiltForward (b : ℝ) : Prop :=
  (j:ℝ) = 0 → 1 < b →
  (∀ t, ContDiff ℝ 1 (s t).a) → (∀ t, ContDiff ℝ 1 (m t).p) → (∀ t, Continuous (m t).q) →
  (∀ t x, (d t).D x = (deriv (s t).a x + (s t).a x * (b * cirPriceBandScore 0 x) + (s t).a x) / 2) →
  (∀ t x, (d t).score x = cirMovingMarketScore b j x) →
  (∀ t x, (d t).c x / Real.sqrt (rate/ν) = (s t).ρ x * Real.sqrt ((s t).a x) * ξ) →
  ∀ g : G, (∀ᵐ t ∂τ, ∃ hb : α[π₀ t] ≤ rate/4, Eqn[t,hb,g]) →
    (∀ t : Θ, ∀ᵐ z ∂μe, 0 ≤ Real.exp (α[t]*z.2/2) + Tr[g] t z) →
    IsCIRMovingProbabilityForward hT ν rate ξ b (fun t => A[t]) (fun t => C₀[t]) Law[b,g]

theorem cirMovingUntilt_forward (b : ℝ) :
    HasCIRMovingUntiltForward hν hr j s d hT hT' m b := by
  intro hj hb hs hp hq hd hl hc g he hn
  have hw := exists_cirMovingUntilt hν hr j s hT.le hT' g
  let w := hw.choose
  have h := hw.choose_spec
  have hw₁ : ∀ᵐ t ∂τ, w.val.1 t = D (π₀ t) (g.val.1 t) := h.mono fun _ e => e.1
  have hw₂ := cirMovingUntilt_nonneg hν hr j s hT.le hT' g w hw₁ hn
  have hu : ∀ᵐ z ∂μe, S U₀ z = 1 := by
    filter_upwards [cirMovingReferenceGraph_state hν hr (j:ℝ) false
      (show (0:ℝ) ≤ rate/4 by positivity)] with z hz
    rw [hz,zero_mul,zero_div,Real.exp_zero]
  have hρ : Law[b,g] = (fun t : Θ =>
      (cirPriceGammaLaw ν rate (cirStationaryPriceDensity b)).withDensity
        (fun z => ENNReal.ofReal (1 + Tr[w] t z))) := by
    funext t
    exact congrArg (fun y : H => (cirPriceGammaLaw ν rate (cirStationaryPriceDensity b)).withDensity
      (fun z => ENNReal.ofReal (1+y z))) (cirMovingUntilt_trace hν hr j s hT.le hT' g w hw₁ t).symm
  rw [hρ]
  refine cirMovingBandGenerator_forward hν hr (j:ℝ) hT hj hb ξ _ _ U₀ hu w hw₂ ?_
  filter_upwards [he,h] with t hf h₀
  exact cirMovingUntilt_generator hν hr j (s (π₀ t)) ξ (d (π₀ t)) (m t) hb hj
    (hs _) (hp t) (hq t) (hd _) (hl _) ha[π₀ t] hf.choose (hc _) _ _ _ _
    hf.choose_spec h₀.1 h₀.2

end DufetelleMath.MathematicalFinance
