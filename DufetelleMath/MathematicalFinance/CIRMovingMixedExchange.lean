/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingMixedCoordinates

/-! Integration by parts for the mixed current in the conjugated light equation. -/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
namespace DufetelleMath.MathematicalFinance
open DufetelleMath.Analysis

open DufetelleMath.MeasureTheory
open InnerProductSpace
set_option backward.isDefEq.respectTransparency false
attribute [local instance] cirMovingPrincipalFormGraphGroup cirMovingPrincipalFormGraphSpace
variable {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]
local notation "μe" => cirEnergyMeasure ν rate j false
local notation "V" => (cirClosedEnergyGraph ν rate μe : Type)
local notation "H" => (Lp ℝ 2 μe : Type)
local notation "S" => cirClosedEnergyGraph_component ν rate μe 0
local notation "X" => cirClosedEnergyGraph_component ν rate μe 1
local notation "Y" => cirClosedEnergyGraph_component ν rate μe 2
variable (α : ℝ) (ha : 0 ≤ α)
local notation "D" => cirPivotInverseTilt hν (rate := rate) j false α ha
local notation "T" => cirEnergyGraph_inverseTilt hν hr j false α ha
local notation "G" => cirMovingClosedVerticalGradient hν hr j false α
local notation "Z" => cirMovingClosedVerticalGradient hν hr j false (-α)

local notation "B" => (Lp ℝ ⊤ μe : Type)
local notation "M" => lpTopMultiplier μe 2
local notation "F" => cirCovarianceFlux hν hr j false
local notation "K" => cirMixedVerticalFlux hν hr j
local notation "δ" => Real.sqrt (rate/ν)
local notation "A[" l "]" => cirEnergyFluxTestCoordinate hν hr j false false
  (Lp.aestronglyMeasurable l) (ae_norm_le_Lp_top l)

include ha in
/-- Exchange between the horizontal and vertical representations of a
mixed factor current after conjugation. The score uses the original
price density, and the test carries the opposite vertical correction. -/
theorem cirMovingMixedExchange (u : V) (c d l : B) {c₀ q : ℝ → ℝ}
    (hc : ContDiff ℝ 1 c₀) (hq : Continuous q)
    (ec : ∀ᵐ z ∂μe, c z = c₀ z.1)
    (ed : ∀ᵐ z ∂μe, d z = deriv c₀ z.1 + c₀ z.1 * q z.1)
    (el : ∀ᵐ z ∂μe, l z = cirPriceBandScore j z.1 - q z.1)
    (f : H)
    (hf : f =ᵐ[μe] fun z => c z * (1/δ*G u z + (ν-rate*z.2)*S u z/Real.sqrt (rate*z.2/ν)))
    (v : V) :
    ⟪K c d u,Z v⟫_ℝ = ⟪f,A[l] v⟫_ℝ := by
  have hp : Continuous (fun w : V => ⟪K c d u,Z w⟫_ℝ) :=
    continuous_const.inner (𝕜 := ℝ) (Z).continuous
  have hq' : Continuous (fun w : V => ⟪f,A[l] w⟫_ℝ) :=
    continuous_const.inner (𝕜 := ℝ) (A[l]).continuous
  refine (denseRange_cirEnergyGraph_inverseTilt hν hr j false α ha).induction_on v
    (isClosed_eq hp hq') ?_
  intro w
  have h := congrArg (fun b : V →L[ℝ] V →L[ℝ] ℝ => b (T u) w)
    (cirMixedVerticalForm_eq_covariance hν hr j c d l hc hq ec ed el)
  change ⟪K c d (T u),Y w⟫_ℝ = ⟪M c (F (T u)),A[l] w⟫_ℝ at h
  rw [cirMixedVerticalFlux_inverseTilt,cirMovingCovariance_inverseTilt hν hr j α ha u c f hf] at h
  change ⟪K c d u,Z (T w)⟫_ℝ = ⟪f,A[l] (T w)⟫_ℝ
  rw [cirEnergyGraph_inverseTilt_vertical_test,cirMovingTest_inverseTilt,
    cirPivotInverseTilt_symmetric,cirPivotInverseTilt_symmetric]
  exact h

end DufetelleMath.MathematicalFinance
