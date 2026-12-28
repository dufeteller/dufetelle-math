/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRLightReference

/-! A uniform tolerance for the physical light equation on a fixed band. -/

open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

attribute [local instance] cirUniformRankedHeavyGraphGroup cirUniformRankedHeavyGraphSpace

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (ξ j : ℝ)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]

local notation "μ" => cirEnergyMeasure ν rate j false
local notation "τ" => volume.restrict (Ioc (0 : ℝ) T)
local notation "V" => (cirClosedEnergyGraph ν rate μ : Type)
local notation "G" => cirPhysicalJetTimeGraph ν rate j T false
local notation "F" => cirPhysicalJetSource ν rate j T false
local notation "B" => (Lp ℝ ⊤ μ : Type)
local notation "H" => (Lp ℝ 2 μ : Type)
local notation "S[" i "]" => cirClosedEnergyGraph_component ν rate μ i
local notation "R[" l "]" => cirPhysicalFluxPairSource hν hr j false l 0
local notation "Loc" => cirLocalSpatialForm hν hr ξ j false
local notation "Full" => cirFullLinearizedSpatialForm hν hr j ξ
local notation "BC" => BoundedContinuousFunction ℝ ℝ
local notation "P[" g "]" => cirPriceCoefficientLiftWeight hν hr j false (cirBoundedPriceCoefficient j g)

open DufetelleMath.MeasureTheory

/-- Common bound for the three horizontal coefficients and the test score. -/
noncomputable def cirLightProfileBudget (a Q C : ℝ) :=
  max (max |a| (|a/2| * (1+Q))) (max C (1+Q))

theorem cirLightProfileBudget_nonneg (a Q C : ℝ) : 0 ≤ cirLightProfileBudget a Q C :=
  (abs_nonneg _).trans ((le_max_left _ _).trans (le_max_left _ _))

omit [IsLocallyFiniteMeasure μ] in
theorem norm_cirLightProfile_le (a₀ Q C : ℝ) (q c₀ : ℝ → ℝ) (a b c L : B)
    (hq : ∀ x, |q x| ≤ Q) (hc₀ : ∀ x, |c₀ x| ≤ C)
    (ha : ∀ᵐ z ∂μ, a z = a₀) (hb : ∀ᵐ z ∂μ, b z = a₀/2 * (1 + q z.1))
    (hc : ∀ᵐ z ∂μ, c z = c₀ z.1) (hl : ∀ᵐ z ∂μ, L z = cirPriceBandScore j z.1 - q z.1) :
    ‖(a,b,c)‖ ≤ cirLightProfileBudget a₀ Q C ∧ ‖L‖ ≤ cirLightProfileBudget a₀ Q C := by
  let M := cirLightProfileBudget a₀ Q C
  have hm := cirLightProfileBudget_nonneg a₀ Q C
  have h₁ : max |a₀| (|a₀/2| * (1+Q)) ≤ M := le_max_left _ _
  have h₂ : max C (1+Q) ≤ M := le_max_right _ _
  refine ⟨max_le ?_ (max_le ?_ ?_),?_⟩
  · refine cirCoefficient_norm_le_of_ae j false hm a ?_
    filter_upwards [ha] with z hz
    rw [hz,Real.norm_eq_abs]
    exact (le_max_left _ _).trans h₁
  · refine cirCoefficient_norm_le_of_ae j false hm b ?_
    filter_upwards [hb] with z hz
    rw [hz,Real.norm_eq_abs,abs_mul]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg (a₀/2))) ((le_max_right _ _).trans h₁)
    simpa only [abs_one] using (abs_add_le 1 (q z.1)).trans (add_le_add le_rfl (hq z.1))
  · refine cirCoefficient_norm_le_of_ae j false hm c ?_
    filter_upwards [hc] with z hz
    rw [hz,Real.norm_eq_abs]
    exact (hc₀ z.1).trans ((le_max_left _ _).trans h₂)
  · refine cirCoefficient_norm_le_of_ae j false hm L ?_
    filter_upwards [hl] with z hz
    rw [hz]
    exact (norm_sub_le _ _).trans ((add_le_add (norm_cirPriceBandScore_le j z.1)
      (show ‖q z.1‖ ≤ Q from hq z.1)).trans ((le_max_right _ _).trans h₂))

private theorem exists_half_tolerance {K M κ : ℝ} (hK : 0 ≤ K) (hM : 0 ≤ M) (hκ : 0 < κ) :
    ∃ ε : ℝ, 0 < ε ∧ K*(M*(5*ε+7*ε/2)) ≤ κ/2 := by
  let c := K*(M*(5+7/2))
  have hc : 0 < c+1 := by unfold c; positivity
  let ε := κ/2/(c+1)
  have he : 0 < ε := by unfold ε; positivity
  refine ⟨ε,he,?_⟩
  calc
    K*(M*(5*ε+7*ε/2)) = c*ε := by unfold c; ring
    _ ≤ (c+1)*ε := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) he.le
    _ = κ/2 := mul_div_cancel₀ _ hc.ne'

local notation "K" => cirSpatialCoefficientPerturbationConstant hν hr ξ j false
  (cirLocalHorizontalFluxCoefficientMap hν hr j false)

/-- The tolerance is fixed once the reference budgets, band and margin
have been fixed. It involves no time horizon or particular solution. -/
def IsCIRLightTolerance (a Q C κ ε : ℝ) : Prop :=
  let M := cirLightProfileBudget a Q C
  K M*(M*(5*ε+7*ε/2)) ≤ κ/2

theorem exists_cirLightTolerance (a Q C : ℝ) {κ : ℝ} (hκ : 0 < κ) :
    ∃ ε : ℝ, 0 < ε ∧ IsCIRLightTolerance hν hr ξ j a Q C κ ε :=
  exists_half_tolerance (cirSpatialCoefficientPerturbationConstant_nonneg hν hr ξ j false
    (cirLocalHorizontalFluxCoefficientMap hν hr j false) (cirLightProfileBudget_nonneg a Q C))
    (cirLightProfileBudget_nonneg a Q C) hκ

end DufetelleMath.MathematicalFinance
