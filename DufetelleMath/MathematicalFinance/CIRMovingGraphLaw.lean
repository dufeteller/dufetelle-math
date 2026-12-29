/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingTraceSquare
import DufetelleMath.MathematicalFinance.CIRMovingUntiltNonneg

/-! The central light graph supplies continuity and occupation integrability of the probability law. -/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
namespace DufetelleMath.MathematicalFinance
open DufetelleMath.Analysis

private theorem trace_spaceTime_band {ν rate T b : ℝ} (hν : 1 < ν) (hr : 0 < rate)
    (j : ℤ) (hj : j = 0) (hb : 1 < b)
    (u : C(Icc (0:ℝ) T,Lp ℝ 2 (cirEnergyMeasure ν rate (j:ℝ) false)))
    (hu : ∀ t, ∀ᵐ z ∂cirEnergyMeasure ν rate (j:ℝ) false, 0 ≤ 1 + u t z)
    (hm : ∀ t, IsProbabilityMeasure ((cirPriceGammaLaw ν rate (cirStationaryPriceDensity b)).withDensity
      (fun z => ENNReal.ofReal (1 + u t z)))) :
    HasCIRSpaceTimeLaw (fun t => (cirPriceGammaLaw ν rate (cirStationaryPriceDensity b)).withDensity
      (fun z => ENNReal.ofReal (1 + u t z))) := by
  subst j
  exact cirMovingTrace_spaceTime hν hr _ (isCIRRegularReference_stationary hν hr T hb.le) u hu hm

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

local notation "Law[" b "," g "]" => (fun t : Θ =>
  (cirPriceGammaLaw ν rate (cirStationaryPriceDensity b)).withDensity
    (fun z => ENNReal.ofReal (1 + D₀[t] (Tr[g] t) z)))

/-- The probability measures from the transformed generator form a
single continuous law with all polynomial factor moments. -/
def HasCIRMovingGraphLaw : Prop :=
  (j:ℝ) = 0 → ∀ {b : ℝ}, 1 < b → ∀ g : G,
    (∀ t : Θ, ∀ᵐ z ∂μe, 0 ≤ Real.exp (α[t]*z.2/2) + Tr[g] t z) →
    (∀ t, IsProbabilityMeasure (Law[b,g] t)) → HasCIRSpaceTimeLaw Law[b,g]

theorem cirMovingGraph_spaceTime : HasCIRMovingGraphLaw hν hr j s hT hT' := by
  intro hj b hb g hg hp
  have hj' : j = 0 := Int.cast_eq_zero.mp hj
  have hw := exists_cirMovingUntilt hν hr j s hT.le hT' g
  let w := hw.choose
  have hw₁ : ∀ᵐ t ∂τ, w.val.1 t = D (π₀ t) (g.val.1 t) := hw.choose_spec.mono fun _ e => e.1
  have hw₂ := cirMovingUntilt_nonneg hν hr j s hT.le hT' g w hw₁ hg
  have he : (fun t : Θ => D₀[t] (Tr[g] t)) = Tr[w] :=
    funext fun t => (cirMovingUntilt_trace hν hr j s hT.le hT' g w hw₁ t).symm
  let ρ := fun u : Θ → H => fun t : Θ =>
    (cirPriceGammaLaw ν rate (cirStationaryPriceDensity b)).withDensity
      (fun z => ENNReal.ofReal (1+u t z))
  have hl := congrArg ρ he
  refine (congrArg HasCIRSpaceTimeLaw hl).mpr ?_
  have hw₃ : ∀ t, IsProbabilityMeasure (ρ (Tr[w]) t) :=
    (congrArg (fun m : Θ → Measure (ℝ × ℝ) => ∀ t, IsProbabilityMeasure (m t)) hl).mp hp
  exact trace_spaceTime_band hν hr j hj' hb (Tr[w]) hw₂ hw₃

end DufetelleMath.MathematicalFinance
