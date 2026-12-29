/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingUntiltBalance
import DufetelleMath.MathematicalFinance.CIRGeneratorForward
import DufetelleMath.MathematicalFinance.CIRMovingLightFamilies

/-! Generator form at the central band with the stationary reference density. -/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
namespace DufetelleMath.MathematicalFinance
open DufetelleMath.Analysis

set_option backward.isDefEq.respectTransparency false
attribute [local instance] cirMovingPrincipalFormGraphGroup cirMovingPrincipalFormGraphSpace
variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]
local notation "μe" => cirEnergyMeasure ν rate j false
local notation "V" => (cirClosedEnergyGraph ν rate μe : Type)
local notation "M" => (Lp ℝ ⊤ μe : Type)
local notation "H" => (Lp ℝ 2 μe : Type)
local notation "S" => cirClosedEnergyGraph_component ν rate μe 0
local notation "Θ" => Icc (0:ℝ) T
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "G" => zeroTraceTimeGraph (μ:=τ) (hilbertPivotMass S) 0
local notation "Q[" b "]" => cirStationaryPriceDensity b
local notation "F[" b "]" => cirStationaryMassPriceProfile b

/-- Generator equation with zero time reaction in a price band.
The ratio is taken against the weight of the central band. -/
def IsCIRMovingBandGenerator (ξ : ℝ) (A C f : ℝ → ℝ) (u : V) (du : V →L[ℝ] ℝ) : Prop :=
  ContDiff ℝ 1 A ∧ Continuous C ∧
  ∃ (q : ℝ → ℝ) (a b c l : M), IsCIRGeneratorProfile j A C q f a b c l ∧
    du + cirLocalSpatialForm hν hr ξ j false a b c l 0 0 u = 0

/-- At the origin, the band generator with constant reference satisfies
the full physical generator equation with zero time derivative of the ratio. -/
theorem cirMovingBandGenerator_zero [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate 0 false)]
    (ξ : ℝ) (A C f : ℝ → ℝ)
    (u : cirClosedEnergyGraph ν rate (cirEnergyMeasure ν rate 0 false))
    (du : (cirClosedEnergyGraph ν rate (cirEnergyMeasure ν rate 0 false) : Type) →L[ℝ] ℝ)
    (h : IsCIRMovingBandGenerator hν hr 0 ξ A C f u du) :
    IsCIRGeneratorEquationAt hν hr ξ A C f (fun _ => 0) u du := by
  obtain ⟨ha,hc,q,a,b,c,l,hp,he⟩ := h
  refine ⟨ha,hc,q,a,b,c,l,0,hp,?_,he⟩
  filter_upwards [Lp.coeFn_zero ℝ ⊤ (cirEnergyMeasure ν rate 0 false)] with z hz
  rw [hz,Pi.zero_apply,zero_mul]

end DufetelleMath.MathematicalFinance
