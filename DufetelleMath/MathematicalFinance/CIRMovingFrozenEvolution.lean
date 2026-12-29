/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.PivotFormFlow
import DufetelleMath.MathematicalFinance.CIRMovingFrozenContinuity
import DufetelleMath.MathematicalFinance.CIRMovingFrozenBounds
import DufetelleMath.MathematicalFinance.CIRLocalPivotAction

/-! Existence and positivity of the homogeneous evolution on each translated light interval. -/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
namespace DufetelleMath.MathematicalFinance
open DufetelleMath.Analysis

open TopologicalSpace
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

include hT' in
/-- A common homogeneous evolution for the clamped frozen market on
all translated intervals. The two relative increments are kept fixed. -/
theorem exists_cirMovingFrozenFlow (hξ : 0 < ξ)
    (ht : IsCIRMovingTolerance hν hr a₀ a₁ r B ξ ε)
    (h : HasCIRMovingPricePath s d) (hm : HasCIRMovingIncrementPath m) :
    ∃ F : ℝ → ℝ → Op, IsPivotFormFlow S Form F := by
  let _ : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  let _ : SecondCountableTopology (Lp (EuclideanSpace ℝ (Fin 3)) 2 μe) := inferInstance
  let _ : CompleteSpace V := cirClosedEnergyGraph_completeSpace ν rate μe
  let _ : SeparableSpace V := inferInstanceAs (SeparableSpace (cirClosedEnergyGraph ν rate μe))
  have hk : 0 < κ := cirMovingPrincipalCoercivity_pos (s (cl 0)).positive (s (cl 0)).gap hξ
  have hb : 0 ≤ β := le_max_left _ _
  have hc := continuous_cirMovingFrozenForm_pair hν hr j s d hT hT' m h hm
  exact exists_pivotFormFlow S Form
    (cirClosedEnergyGraph_state_injective hν hr (j:ℝ) false)
    (denseRange_cirClosedEnergyGraph_state hν hr (j:ℝ) false)
    (fun u v => ((hc u v).comp (cl).continuous).measurable)
    (fun t => norm_cirMovingFrozenForm_le hν hr j s d hT' m ht (cl t))
    (show 0 < κ/4 by positivity) (show 0 ≤ 2*β by positivity)
    (fun t => cirMovingFrozenForm_shifted_garding hν hr j s d hT' m hξ ht (cl t))

include hT' in
theorem cirMovingFrozenFlow_nonnegative (hξ : 0 < ξ)
    (ht : IsCIRMovingTolerance hν hr a₀ a₁ r B ξ ε) {F : ℝ → ℝ → Op}
    (h : IsPivotFormFlow S Form F) (a b : ℝ) (hab : a ≤ b) (p : H)
    (hp : ∀ᵐ z ∂μe, 0 ≤ p z) : ∀ᵐ z ∂μe, 0 ≤ F a b p z := by
  obtain ⟨hl,G,hG,hz⟩ := h a b hab
  have hk : 0 < κ := cirMovingPrincipalCoercivity_pos (s (cl 0)).positive (s (cl 0)).gap hξ
  have hb : 0 ≤ β := le_max_left _ _
  have hloc : IsCIRLocalPivotAction (j:ℝ) false G (κ/4) (2*β) := by
    refine ⟨_,hG,ae_of_all _ fun t =>
      cirMovingFrozenForm_shifted_garding hν hr j s d hT' m hξ ht (cl (a+t)),?_⟩
    exact ae_of_all _ fun t u => cirMovingFrozenForm_negativePart hν hr j false
      (s (cl (a+t))) ξ (d (cl (a+t))) (α[cl (a+t)]) (m (cl (a+t))) u
  exact IsCIRLocalPivotAction.terminal_nonneg hν hr hl (j:ℝ) false hloc
    (by positivity) (by positivity) hz p hp

end DufetelleMath.MathematicalFinance
