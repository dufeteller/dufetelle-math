/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingUntiltTrace

/-! Remove the tilt from the sign comparison at every date without changing the reference density. -/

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
  (hT : 0 ≤ T) (hT' : T ≤ cirMovingCommonDuration hν hr a₀ a₁ r B ξ)
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "Θ" => Icc (0:ℝ) T
local notation "π₀" => projIcc 0 T hT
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
local notation "Tr[" g "]" => zeroTracePivotTrace hT S g

omit [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j:ℝ) false)] in
/-- Multiplication by the strictly positive inverse exponential preserves
the sign of the physical density and takes the reference back to one. -/
theorem cirMovingUntilt_pivot_nonneg (t : Θ) (x : H)
    (hx : ∀ᵐ z ∂μe, 0 ≤ Real.exp (α[t]*z.2/2) + x z) :
    ∀ᵐ z ∂μe, 0 ≤ 1 + D₀[t] x z := by
  filter_upwards [hx,cirPivotInverseTilt_ae hν (j:ℝ) false α[t] ha[t] x] with z h he
  have hp := mul_nonneg (Real.exp_pos ((-α[t]/2)*z.2)).le h
  rw [mul_add,← Real.exp_add,show -α[t]/2*z.2 + α[t]*z.2/2 = 0 by ring,Real.exp_zero] at hp
  rw [he]
  exact hp

def HasCIRMovingUntiltNonneg : Prop :=
  ∀ g w : G, (∀ᵐ t ∂τ, w.val.1 t = D (π₀ t) (g.val.1 t)) →
    (∀ t : Θ, ∀ᵐ z ∂μe, 0 ≤ Real.exp (α[t]*z.2/2) + Tr[g] t z) →
    ∀ t : Θ, ∀ᵐ z ∂μe, 0 ≤ 1 + Tr[w] t z

theorem cirMovingUntilt_nonneg : HasCIRMovingUntiltNonneg hν hr j s hT hT' := by
  intro g w hw hg t
  have he := cirMovingUntilt_trace hν hr j s hT hT' g w hw t
  exact (congrArg (fun x : H => ∀ᵐ z ∂μe, 0 ≤ 1 + x z) he).mpr
    (cirMovingUntilt_pivot_nonneg hν hr j s hT' t (Tr[g] t) (hg t))

end DufetelleMath.MathematicalFinance
