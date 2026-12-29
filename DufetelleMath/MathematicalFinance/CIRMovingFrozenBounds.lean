/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingFrozenTolerance
import DufetelleMath.MathematicalFinance.CIRMovingFrozenForm
import DufetelleMath.MathematicalFinance.CIRMovingLightLocalBounds
import DufetelleMath.MathematicalFinance.CIREnergyFormPerturbation

/-! Uniform operator norm and Gårding estimate for all frozen light time slices. -/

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
variable {ν rate a₀ a₁ r B ξ T ε : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℤ)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j:ℝ) false)]
  (s : Icc (0:ℝ) T → CIRMovingSurfaceAt a₀ a₁ r)
  (d : Icc (0:ℝ) T → CIRMovingDriftAt B) (hT : 0 ≤ T)
  (hT' : T ≤ cirMovingCommonDuration hν hr a₀ a₁ r B ξ)
  (m : Icc (0:ℝ) T → CIRMovingIncrementAt ε)
local notation "Θ" => Icc (0:ℝ) T
local notation "μe" => cirEnergyMeasure ν rate (j:ℝ) false
local notation "V" => (cirClosedEnergyGraph ν rate μe : Type)
local notation "Y" => (V →L[ℝ] ℝ)
local notation "H" => (Lp ℝ 2 μe : Type)
local notation "S" => cirClosedEnergyGraph_component ν rate μe 0
local notation "X" => cirClosedEnergyGraph_component ν rate μe 1
local notation "R" => cirMovingPrincipalRadius hν hr a₀ a₁ r
local notation "L" => cirMovingCommonSpeed hν hr a₀ a₁ r B ξ
local notation "κ" => cirMovingPrincipalCoercivity ν rate a₀ r ξ
local notation "β" => cirMovingCommonMass hν hr a₀ a₁ r B ξ
local notation "α[" t "]" => R-L*((t):ℝ)
local notation "I[" t "]" => cirMovingCurrentIncrement hν hr j false (s t) ξ (d t) (α[t]) (m t)
local notation "A[" t "]" => cirMovingFrozenForm hν hr j false (s t) ξ (d t) (α[t]) (m t)
local notation "U[" t "]" => cirMovingPriceCorrection hν hr (j:ℝ) false (d t)

noncomputable local instance frozenLightFormGroup : NormedAddCommGroup (V →L[ℝ] Y) :=
  @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ _ _ inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance (RingHom.id ℝ) inferInstance

local notation "E" => cirMovingLightLocalPath hν hr j s d (ξ := ξ)
local notation "K" => cirMovingIncrementBudget hν hr false B a₁ ξ
local notation "C" => Real.sqrt (rate/ν)*cirHardyMultiplierBudget ν rate false
local notation "M₀" => cirMovingLightFormBudget hν hr a₀ a₁ r B ξ
local notation "M₁" => cirMovingRankLoadBudget hν hr false a₁ B

include hT' in
theorem norm_cirMovingFrozenForm_le (ht : IsCIRMovingTolerance hν hr a₀ a₁ r B ξ ε) (t : Θ) :
    ‖A[t]‖ ≤ M₀ + M₁ + κ/4 := by
  have ha := cirMovingCommonTilt_range hν hr (s t) t.2.1 (t.2.2.trans hT')
  have hi := norm_cirMovingCurrentIncrement_le hν hr j false (s t) ξ (d t) (α[t]) (m t)
    ha.1.le ha.2.2.2
  have hd : 0 ≤ 1+B*C := by
    have hB := (abs_nonneg _).trans ((d t).bound_score 0)
    have hC := norm_cirMovingRootMass_le hν hr j false
    exact add_nonneg zero_le_one (mul_nonneg hB ((norm_nonneg _).trans hC))
  have hx : ‖X + U[t]‖ ≤ 1+B*C :=
    ContinuousLinearMap.opNorm_le_bound _ hd (norm_cirMovingPriceTest_le hν hr j false (d t))
  have hf := (norm_cirEnergyFluxForm_single_le I[t] (X + U[t])).trans
    ((mul_le_mul hi hx (norm_nonneg _) ((norm_nonneg _).trans hi)).trans (ht false))
  exact (norm_add_le (E t) (cirEnergyFluxForm I[t] 0 (X+U[t]) 0)).trans
    (add_le_add (norm_cirMovingLightLocalPath_le hν hr j s d hT' t) hf)

include hT' in
theorem cirMovingFrozenForm_shifted_garding (hξ : 0 < ξ)
    (ht : IsCIRMovingTolerance hν hr a₀ a₁ r B ξ ε) (t : Θ) (u : V) :
    κ/4 * ‖u‖^2 ≤ A[t] u u + 2*β/2 * ‖S u‖^2 := by
  have ha := cirMovingCommonTilt_range hν hr (s t) t.2.1 (t.2.2.trans hT')
  rw [show 2*β/2 = β by ring]
  exact cirMovingFrozenForm_garding hν hr j false (s t) ξ (d t) (α[t]) (m t) ha.1.le ha.2.2.2
    hξ (ht false) u

end DufetelleMath.MathematicalFinance
