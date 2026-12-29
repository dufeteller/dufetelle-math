/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.PivotFormTesting
import DufetelleMath.MathematicalFinance.CIRMovingFrozenEvolution
import DufetelleMath.MathematicalFinance.CIRMovingTestPath

/-! Testing a translated homogeneous orbit with an inverse exponential weight. -/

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
local notation "cl" => clampTimeInterval hT
local notation "Form" => (fun t : ℝ => A[cl t])
local notation "Op" => (H →L[ℝ] H)
local notation "D" => cirMovingTestPath hν hr j s hT'
local notation "P" => cirMovingTailPotential hν hr (j:ℝ) false
local notation "Pot" => ((L/2) • P)
local notation "pr" => projIcc 0 T hT
local notation "Delta[" t "," u "]" => ((-A[t] u + Pot u).comp (D t))

/-- The potential term cancels the time derivative of the moving weight
also when the starting date is strictly positive. -/
theorem cirMovingFrozenFlow_test {F : ℝ → ℝ → Op} (h : IsPivotFormFlow S Form F)
    (a b : Θ) (hab : a ≤ b) (v : H) (w : V) (g : ℝ → ℝ)
    (hg : ∀ r ∈ Ioo 0 (b.val-a.val), ∀ u : V, F a (a.val+r) v = S u →
      g r = Delta[cl (a.val+r),u] w) :
    IntegrableOn g (Ioc 0 (b.val-a.val)) ∧
      ⟪F a b v,S (D b w)⟫_ℝ - ⟪v,S (D a w)⟫_ℝ =
        ∫ r in Ioc 0 (b.val-a.val), g r := by
  let p (r : ℝ) := D (pr (a.val+r)) w
  have hc : Continuous p :=
    ((continuous_cirMovingTestPath hν hr j s hT hT').comp
      (continuous_projIcc.comp (continuous_const.add continuous_id))).clm_apply continuous_const
  have he (r : ℝ) (hr' : r ∈ Icc 0 (b.val-a.val)) : a.val+r ∈ Icc 0 T :=
    ⟨add_nonneg a.2.1 hr'.1,(le_sub_iff_add_le'.mp hr'.2).trans b.2.2⟩
  have he₁ : p (b.val-a.val) = D b w := by
    unfold p
    rw [add_sub_cancel,projIcc_of_mem hT b.2]
  have he₀ : p 0 = D a w := by
    unfold p
    rw [add_zero,projIcc_of_mem hT a.2]
  obtain ⟨K,hK⟩ := cirMovingTestPath_lipschitz hν hr j s hT hT'
  rw [← he₁,← he₀]
  refine IsPivotFormFlow.balance S Form h (s:=a.val) (t:=b.val) hab v p g hc.continuousOn
    (K:=‖S‖ * (K * ‖w‖)) ?_ ?_
  · intro l hl k hk
    have hg' := hK (pr (a.val+l)) (pr (a.val+k))
    rw [projIcc_of_mem hT (he l hl),projIcc_of_mem hT (he k hk)] at hg'
    change _ ≤ K*‖a.val+l-(a.val+k)‖ at hg'
    rw [add_sub_add_left_eq_sub] at hg'
    unfold p
    rw [← map_sub,projIcc_of_mem hT (he l hl),projIcc_of_mem hT (he k hk)]
    refine ((S).le_opNorm _).trans ?_
    have h₀ := ContinuousLinearMap.le_of_opNorm_le _ hg' w
    exact (mul_le_mul_of_nonneg_left h₀ (norm_nonneg _)).trans_eq (by ring)
  · intro l hl u hu
    have ht : a.val+l ∈ Ioo 0 T :=
      ⟨add_pos_of_nonneg_of_pos a.2.1 hl.1,(lt_sub_iff_add_lt'.mp hl.2).trans_le b.2.2⟩
    have hd := (hasDerivAt_cirMovingTestPath hν hr j s hT hT' u w _ ht).comp l
      ((hasDerivAt_id' l).const_add a.val)
    have hcl : cl (a.val+l) = pr (a.val+l) := by
      rw [clampTimeInterval_apply_of_mem hT (Ioo_subset_Icc_self ht),
        projIcc_of_mem hT (Ioo_subset_Icc_self ht)]
    rw [hg l hl u hu]
    change HasDerivAt _ ((-(A[cl (a.val+l)] u (D (cl (a.val+l)) w)) +
      Pot u (D (cl (a.val+l)) w)) + A[cl (a.val+l)] u (p l)) _
    rw [hcl,show p l = D (pr (a.val+l)) w from rfl,neg_add_cancel_comm]
    rw [mul_one] at hd
    exact hd

end DufetelleMath.MathematicalFinance
