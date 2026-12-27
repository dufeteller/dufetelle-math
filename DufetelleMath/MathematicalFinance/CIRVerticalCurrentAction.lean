/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRLinearCurrentAction
import DufetelleMath.MathematicalFinance.CIRMeasurableVerticalForm

/-! Measurable time slices for the two additional action families. -/

open TopologicalSpace Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis DufetelleMath.MeasureTheory

attribute [local instance] cirContinuousFormNormedGroup cirContinuousFormNormedSpace

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]

local notation "μ" => cirEnergyMeasure ν rate j false
local notation "V" => (cirClosedEnergyGraph ν rate μ : Type)
local notation "H" => (Lp ℝ 2 μ : Type)
local notation "B" => (Lp ℝ ⊤ μ : Type)
local notation "Dual" => (V →L[ℝ] ℝ)
local notation "Form" => (V →L[ℝ] Dual)
local notation "S[" i "]" => cirClosedEnergyGraph_component ν rate μ i
local notation "J" => cirJointCurrentForm hν hr j
local notation "Y" => cirPerturbedVerticalEnergyForm hν hr j false
local notation "W" => (B × B × B)
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

local notation "τ" => volume.restrict (Ioc 0 T)
local notation "U" => (Lp V 2 τ : Type)
local notation "F" => (Lp Dual 2 τ : Type)
local notation "Act" => (U →L[ℝ] F)
local notation "Field" => HasCIRMeasurableField (ν := ν) (rate := rate) j false
local notation "Coeff" => (ℝ → E →L[ℝ] B)
local notation "CJ" => cirJointCurrentVariation hν hr j
local notation "CY" => cirPerturbedVerticalVariation hν hr j

/-- Bounded action of the three vertical coefficients on the light pivot. -/
theorem exists_cirVerticalCurrentAction (z : ℝ → E →L[ℝ] W)
    (ha : ∀ x, Field (fun t => (z t x).1)) (hb : ∀ x, Field (fun t => (z t x).2.1))
    (hc : ∀ x, Field (fun t => (z t x).2.2))
    {M : ℝ} (hM : 0 ≤ M) (hn : ∀ x, ∀ᵐ t ∂τ, ‖z t x‖ ≤ M*‖x‖) :
    HasCIRLinearCurrentAction (ν := ν) (rate := rate) (T := T) j
      (fun t x => Y (z t x) 0) (cirPerturbedVerticalFluxConstant ν rate*M) := by
  let G := fun t => (CY).comp (z t)
  have hK : 0 ≤ cirPerturbedVerticalFluxConstant ν rate := by
    unfold cirPerturbedVerticalFluxConstant
    positivity
  refine hasCIRLinearCurrentAction j _ G
    (fun t x => cirPerturbedVerticalVariation_apply hν hr j (z t x)) ?_ (mul_nonneg hK hM) ?_
  · intro x
    exact measurable_cirPerturbedVerticalEnergyForm hν hr j _ _ _ (ha x) (hb x) (hc x)
  intro x
  refine (hn x).mono fun t ht => ?_
  refine le_trans ?_ (mul_assoc (cirPerturbedVerticalFluxConstant ν rate) M ‖x‖).symm.le
  have hy := norm_cirPerturbedVerticalEnergyForm_le hν hr j false (z t x) 0
  rw [norm_zero,mul_zero,add_zero,mul_one] at hy
  exact hy.trans (mul_le_mul_of_nonneg_left ht hK)

end DufetelleMath.MathematicalFinance
