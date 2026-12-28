/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingRankLoad
import DufetelleMath.MathematicalFinance.CIRMovingHeavyCausal
import Foundations.Analysis.ForcedOrbitInverse

/-! Second-weight equation with both original-gamma rank terms
evaluated on the prescribed light field. -/
open MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance
open DufetelleMath.Analysis

attribute [local instance] cirMovingPrincipalFormGraphGroup cirMovingPrincipalFormGraphSpace

variable {ν rate a₀ a₁ r B ξ T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℤ)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j : ℝ) true)]

local notation "μe" => cirEnergyMeasure ν rate (j : ℝ) true
local notation "V" => (cirClosedEnergyGraph ν rate μe : Type)
local notation "Y" => (V →L[ℝ] ℝ)
local notation "S" => cirClosedEnergyGraph_component ν rate μe 0
local notation "J" => hilbertPivotMass S
local notation "τ" => volume.restrict (Ioc (0 : ℝ) T)
local notation "P" => cirMovingTailPotential hν hr (j : ℝ) true
local notation "R" => cirMovingPrincipalRadius hν hr a₀ a₁ r
local notation "L" => cirMovingCommonSpeed hν hr a₀ a₁ r B ξ
local notation "T₀" => cirMovingCommonDuration hν hr a₀ a₁ r B ξ
local notation "β" => cirMovingCommonMass hν hr a₀ a₁ r B ξ
local notation "κ" => cirMovingPrincipalCoercivity ν rate a₀ r ξ

variable (s : Icc (0 : ℝ) T → CIRMovingSurfaceAt a₀ a₁ r)
  (d : Icc (0 : ℝ) T → CIRMovingDriftAt B) (hT : 0 ≤ T)
  (hT' : T ≤ cirMovingCommonDuration hν hr a₀ a₁ r B ξ)

local notation "A" => cirMovingHeavyForm hν hr j s d hT'
local notation "K" => cirMovingHeavyFormBudget hν hr a₀ a₁ r B ξ
local notation "C" => cirMovingHeavyInverseBudget hν hr a₀ a₁ r B ξ

variable [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j : ℝ) false)]
local notation "V₀" => (cirClosedEnergyGraph ν rate (cirEnergyMeasure ν rate (j : ℝ) false) : Type)
local notation "Θ" => Icc (0:ℝ) T
local notation "K₀" => cirMovingRankLoadBudget hν hr true a₁ B
local notation "K₁" => cirMovingHeavyInverseBudget hν hr a₀ a₁ r B ξ

noncomputable def cirMovingHeavyRankPath (t : Θ) : V₀ →L[ℝ] Y :=
  let ht := cirMovingCommonTilt_range hν hr (s t) t.2.1 (t.2.2.trans hT')
  cirMovingRankLoad hν hr (j : ℝ) true (s t) (d t) (R-L*t) ht.1.le ht.2.2.2

local notation "F" => cirMovingHeavyRankPath hν hr j s d hT'

include hT in
theorem continuous_cirMovingHeavyRankPath_apply (h : HasCIRMovingPricePath s d) (u : V₀) :
    Continuous (fun t => F t u) := by
  let α (t : Θ) := R-L*(t:ℝ)
  have hc : Continuous α :=
    continuous_const.sub (continuous_const.mul continuous_subtype_val)
  have ht (t : Θ) := cirMovingCommonTilt_range hν hr (s t) t.2.1 (t.2.2.trans hT')
  exact continuous_cirMovingRankLoad_apply hν hr (j:ℝ) true
    (fun t => (ht t).1.le) (fun t => (ht t).2.2.2) h ⟨0,le_rfl,hT⟩ hc u

theorem norm_cirMovingHeavyRankPath_le (t : Θ) : ‖F t‖ ≤ K₀ := by
  have ht := cirMovingCommonTilt_range hν hr (s t) t.2.1 (t.2.2.trans hT')
  exact norm_cirMovingRankLoad_le hν hr (j:ℝ) true (s t) (d t) (R-L*t) ht.1.le ht.2.2.2

/-- The operator takes the heavy source and the light state. On each
initial interval the graph norm is controlled by the local norms of
these two inputs with constants independent of the center and date. -/
def HasCIRMovingHeavyForcedInverse : Prop :=
  HasForcedOrbitInverse hT J A F K₁ K₀

theorem exists_cirMovingHeavyForcedInverse (hξ : 0 < ξ) (h : HasCIRMovingPricePath s d) :
    HasCIRMovingHeavyForcedInverse hν hr j s d hT hT' := by
  have hex := exists_cirMovingHeavyInverse hν hr j s d hT hT' hξ h
  let E := Classical.choose hex
  have he : IsOrbitEvolution hT J A E := (Classical.choose_spec hex).1
  exact exists_forcedOrbitInverse hT J A F E he
    (cirMovingHeavyInverse_initial_bound hν hr j s d hT hT' hξ h E he)
    (continuous_cirMovingHeavyRankPath_apply hν hr j s d hT hT' h)
    (norm_cirMovingHeavyRankPath_le hν hr j s d hT')

end DufetelleMath.MathematicalFinance
