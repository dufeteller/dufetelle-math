/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRFrozenRelativeGarding

/-! Gårding stability for the physical quotient and its positive square root. -/

open Filter MeasureTheory
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1300000

namespace DufetelleMath.MathematicalFinance

noncomputable local instance cirCalibrationProfileGardingGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirCalibrationProfileGardingGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

variable {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) (ξ j : ℝ) (heavy : Bool)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]

local notation "μ" => cirEnergyMeasure ν rate j heavy
local notation "V" => (cirClosedEnergyGraph ν rate μ : Type)
local notation "B" => (Lp ℝ ⊤ μ : Type)
local notation "S" => cirClosedEnergyGraph_component ν rate μ 0

/-- The physical quotient and its square root have a common small-increment
budget, including the derivative that occurs in the horizontal current. -/
theorem cirCalibrationProfile_multiplier_envelope {η : Measure (ℝ × ℝ)}
    (h p m : ℝ → ℝ) {ε δ : ℝ} (hε : 0 ≤ ε) (hSmall : ε ≤ 1/4) (hδ : 0 ≤ δ)
    (hVal : ∀ᵐ z ∂η, |h z.1| ≤ ε ∧ |p z.1| ≤ ε ∧ |m z.1| ≤ ε)
    (hDeriv : ∀ᵐ z ∂η, DifferentiableAt ℝ h z.1 ∧ DifferentiableAt ℝ p z.1 ∧ DifferentiableAt ℝ m z.1 ∧
      |deriv h z.1| ≤ δ ∧ |deriv p z.1| ≤ δ ∧ |deriv m z.1| ≤ δ) :
    let R (x : ℝ) := (1+h x)*(1+p x)/(1+m x)
    ∀ᵐ z ∂η, |R z.1-1| ≤ 5*ε ∧ |deriv R z.1| ≤ 7*δ ∧ |Real.sqrt (R z.1)-1| ≤ 5*ε := by
  intro R
  filter_upwards [hVal,hDeriv] with z hV hD
  obtain ⟨hh,hp,hm⟩ := hV
  obtain ⟨dh,dp,dm,hh',hp',hm'⟩ := hD
  have hv := cirRelativeScalarMultiplier_bounds hε hSmall hh hp hm
  have hd := cirRelativeScalarMultiplier_deriv_le hε hSmall hδ hh hp hm dh.hasDerivAt dp.hasDerivAt
    dm.hasDerivAt hh' hp' hm'
  exact ⟨hv.2.2.1,hd.1,hv.2.2.2⟩

/-- Bounds on the three scalar inputs of the recalibration profile give the
local Gårding estimate for the actual frozen price and covariance coefficients. -/
theorem cirLocalSpatialForm_garding_of_recalibration_profile
    (b₀ b₁ : B × B × B) (L σ q : B) (h p m : ℝ → ℝ) {M ε δ κ β : ℝ}
    (hM : 0 ≤ M) (hε : 0 ≤ ε) (hSmall : ε ≤ 1/4) (hδ : 0 ≤ δ) (hb : ‖b₀‖ ≤ M) (hL : ‖L‖ ≤ M)
    (hVal : ∀ᵐ z ∂μ, |h z.1| ≤ ε ∧ |p z.1| ≤ ε ∧ |m z.1| ≤ ε)
    (hDeriv : ∀ᵐ z ∂μ, DifferentiableAt ℝ h z.1 ∧ DifferentiableAt ℝ p z.1 ∧ DifferentiableAt ℝ m z.1 ∧
      |deriv h z.1| ≤ δ ∧ |deriv p z.1| ≤ δ ∧ |deriv m z.1| ≤ δ) :
    let R (x : ℝ) := (1+h x)*(1+p x)/(1+m x)
    (∀ᵐ z ∂μ, b₁.1 z = b₀.1 z*R z.1 ∧
      b₁.2.1 z = b₀.2.1 z*R z.1+(b₀.1 z/2)*deriv R z.1 ∧ b₁.2.2 z = b₀.2.2 z*Real.sqrt (R z.1)) →
    cirSpatialCoefficientPerturbationConstant hν hr ξ j heavy
      (cirLocalHorizontalFluxCoefficientMap hν hr j heavy) M*(M*(5*ε+7*δ/2)) ≤ κ/2 →
    (∀ u : V, κ*‖u‖^2 ≤ cirLocalSpatialForm hν hr ξ j heavy b₀.1 b₀.2.1 b₀.2.2 L σ q u u+β*‖S u‖^2) →
    ∀ u : V, κ/2*‖u‖^2 ≤ cirLocalSpatialForm hν hr ξ j heavy b₁.1 b₁.2.1 b₁.2.2 L σ q u u+β*‖S u‖^2 := by
  intro R hPhys hMargin hG u
  have hEnv := cirCalibrationProfile_multiplier_envelope h p m hε hSmall hδ hVal hDeriv
  exact cirLocalSpatialForm_garding_of_relative_coefficients hν hr ξ j heavy b₀ b₁ L σ q
    hM hε hδ hb hL (fun z => R z.1) (fun z => deriv R z.1) (fun z => Real.sqrt (R z.1)) hEnv hPhys hMargin hG u

end DufetelleMath.MathematicalFinance
