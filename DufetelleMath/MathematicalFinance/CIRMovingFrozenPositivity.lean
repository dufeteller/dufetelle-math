/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingFrozenTolerance
import DufetelleMath.MathematicalFinance.CIRMovingFrozenForm
import DufetelleMath.MathematicalFinance.CIRLocalFormNegativePartPositivity

/-! Positivity in the conjugated pivot for homogeneous frozen evolutions. -/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
namespace DufetelleMath.MathematicalFinance
open DufetelleMath.Analysis

attribute [local instance] cirMovingPrincipalFormGraphGroup cirMovingPrincipalFormGraphSpace
set_option backward.isDefEq.respectTransparency false
variable {ν rate T a₀ a₁ r B ξ ε : ℝ} (hν : 1 < ν) (hr : 0 < rate)
  (hT : 0 ≤ T) (j : ℤ) (heavy : Bool)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j : ℝ) heavy)]
local notation "μe" => cirEnergyMeasure ν rate (j:ℝ) heavy
local notation "V" => (cirClosedEnergyGraph ν rate μe : Type)
local notation "H" => (Lp ℝ 2 μe : Type)
local notation "S" => cirClosedEnergyGraph_component ν rate μe 0
local notation "τ" => volume.restrict (Ioc (0:ℝ) T)
local notation "J" => hilbertPivotMass S
local notation "β" => cirMovingCommonMass hν hr a₀ a₁ r B ξ
local notation "κ" => cirMovingPrincipalCoercivity ν rate a₀ r ξ

/-- Preservation of positivity at every date in the conjugated pivot.
The equation here acts on the total state, including the moving reference. -/
theorem cirMovingFrozenForm_nonneg (hξ : 0 < ξ) (s : ℝ → CIRMovingSurfaceAt a₀ a₁ r)
    (d : ℝ → CIRMovingDriftAt B) (α : ℝ → ℝ) (v : ℝ → CIRMovingIncrementAt ε)
    (ha : ∀ᵐ t ∂τ, 0 ≤ α t ∧ α t ≤ rate/4)
    (he : IsCIRMovingTolerance hν hr a₀ a₁ r B ξ ε)
    (u₀ : V) (u : Lp V 2 (volume : Measure ℝ)) (tr : C(Icc (0:ℝ) T,H))
    {w : ℝ → V →L[ℝ] ℝ} (hw : MemLp w 2 volume) (mw : StronglyMeasurable w)
    (hp : ∀ᵐ t ∂τ, J (u t-u₀) = ∫ l in 0..t, w l)
    (htr : ∀ᵐ t ∂τ, tr (clampTimeInterval hT t) = S (u t))
    (hEq : ∀ᵐ t ∂τ, ∀ z : V,
      w t z + cirMovingFrozenForm hν hr j heavy (s t) ξ (d t) (α t) (v t) (u t) z = 0)
    (hInit : ∀ᵐ z ∂μe, 0 ≤ tr ⟨0,left_mem_Icc.mpr hT⟩ z) :
    ∀ t : Icc (0:ℝ) T, ∀ᵐ z ∂μe, 0 ≤ tr t z := by
  have hk : 0 < κ := cirMovingPrincipalCoercivity_pos (s 0).positive (s 0).gap hξ
  have hβ : 0 ≤ β := le_max_left _ _
  refine ae_nonneg_cirLocalForm_pivotTrace hν hr hT (j:ℝ) heavy
    (fun t => cirMovingFrozenForm hν hr j heavy (s t) ξ (d t) (α t) (v t))
    (show 0 ≤ κ/4 by positivity) (show 0 ≤ 2*β by positivity)
    u₀ u tr hw mw hp htr ?_ hEq ?_ hInit
  · filter_upwards [ha] with t ht z
    rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    exact cirMovingFrozenForm_garding hν hr j heavy (s t) ξ (d t) (α t) (v t)
      ht.1 ht.2 hξ (he heavy) z
  · exact ae_of_all _ fun t =>
      cirMovingFrozenForm_negativePart hν hr j heavy (s t) ξ (d t) (α t) (v t)

end DufetelleMath.MathematicalFinance
