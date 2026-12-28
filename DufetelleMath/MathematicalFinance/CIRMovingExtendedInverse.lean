/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingLightCombined
import Foundations.Analysis.OrbitGardingInverse
import Foundations.Analysis.OrbitEvolutionRestriction

/-! Intermediate inverse on the whole light graph. The additional
penalty still has to be eliminated for centered sources. -/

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
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j : ℝ) false)]

local notation "μe" => cirEnergyMeasure ν rate (j : ℝ) false
local notation "V" => (cirClosedEnergyGraph ν rate μe : Type)
local notation "Y" => (V →L[ℝ] ℝ)
local notation "S" => cirClosedEnergyGraph_component ν rate μe 0
local notation "J" => hilbertPivotMass S
local notation "τ" => volume.restrict (Ioc (0 : ℝ) T)
local notation "P" => cirMovingTailPotential hν hr (j : ℝ) false
local notation "R" => cirMovingPrincipalRadius hν hr a₀ a₁ r
local notation "L" => cirMovingCommonSpeed hν hr a₀ a₁ r B ξ
local notation "T₀" => cirMovingCommonDuration hν hr a₀ a₁ r B ξ
local notation "β" => cirMovingCommonMass hν hr a₀ a₁ r B ξ
local notation "κ" => cirMovingPrincipalCoercivity ν rate a₀ r ξ

noncomputable def cirMovingExtendedBudget (a₀ a₁ r B ξ : ℝ) :=
  cirMovingLightFormBudget hν hr a₀ a₁ r B ξ +
    cirMovingLightPenalty hν hr a₀ a₁ r B ξ * (cirMovingObservationBudget ν rate)^2

noncomputable def cirMovingExtendedInverseBudget (a₀ a₁ r B ξ : ℝ) :=
  let b := 2*cirMovingCommonMass hν hr a₀ a₁ r B ξ
  let c := cirMovingExtendedBudget hν hr a₀ a₁ r B ξ
  let k := cirMovingPrincipalCoercivity ν rate a₀ r ξ/2/4
  let t := cirMovingCommonDuration hν hr a₀ a₁ r B ξ
  max (Real.exp ((2*b)*t)/k) (1+c*Real.exp ((2*b)*t)/k)

variable (s : Icc (0 : ℝ) T → CIRMovingSurfaceAt a₀ a₁ r)
  (d : Icc (0 : ℝ) T → CIRMovingDriftAt B) (hT : 0 ≤ T)
  (hT' : T ≤ cirMovingCommonDuration hν hr a₀ a₁ r B ξ)

local notation "A" => cirMovingLightPath hν hr j s d hT'
local notation "K" => cirMovingExtendedBudget hν hr a₀ a₁ r B ξ
local notation "C" => cirMovingExtendedInverseBudget hν hr a₀ a₁ r B ξ

/-- Fixed-graph inverse of the penalized light equation with the time
potential. The constant uses only the common coefficient bounds and
factor parameters, independently of the center and final date. -/
def HasCIRMovingExtendedInverse : Prop :=
  ∃ E : zeroTraceTimeGraph (μ := τ) J 0 ≃L[ℝ] Lp Y 2 τ,
      IsOrbitEvolution hT J A E ∧ ∀ F, ‖E.symm F‖ ≤ C*‖F‖

theorem exists_cirMovingExtendedInverse (hξ : 0 < ξ) (h : HasCIRMovingPricePath s d) :
    HasCIRMovingExtendedInverse hν hr j s d hT hT' := by
  let _ : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  let _ : SecondCountableTopology (Lp (EuclideanSpace ℝ (Fin 3)) 2 μe) := inferInstance
  let N : NormedAddCommGroup V := (cirClosedEnergyGraph ν rate μe).normedAddCommGroup
  let I : @InnerProductSpace ℝ V _ N.toSeminormedAddCommGroup := inferInstance
  let C₁ : CompleteSpace V := cirClosedEnergyGraph_completeSpace ν rate μe
  let Z : SeparableSpace V := inferInstanceAs (SeparableSpace (cirClosedEnergyGraph ν rate μe))
  let s₀ := s ⟨0,le_rfl,hT⟩
  have hk : 0 < κ := cirMovingPrincipalCoercivity_pos s₀.positive s₀.gap hξ
  have hb : 0 ≤ β := le_max_left _ _
  have hm (u : V) : AEStronglyMeasurable (fun t => A (projIcc 0 T hT t) u) τ :=
    ((continuous_cirMovingLightPath_apply hν hr j s d hT hT' h u).comp
      continuous_projIcc).aestronglyMeasurable
  exact @exists_orbitGardingEvolutionEquiv V (Lp ℝ 2 μe) N I C₁ Z _ _ T T₀ hT hT' S
    (cirClosedEnergyGraph_state_injective hν hr (j:ℝ) false) A hm (κ/2/4) (2*(2*β)) K
    (div_pos (half_pos hk) (by norm_num)) (by positivity)
    (fun t => norm_cirMovingExtendedLightForm_le hν hr j (s t) (d t) t.2.1
      (t.2.2.trans hT') hξ)
    (fun t v => by
      rw [mul_div_cancel_left₀ (2*β) (by norm_num : (2:ℝ) ≠ 0)]
      exact cirMovingExtendedLightForm_garding hν hr j (s t) (d t) t.2.1 (t.2.2.trans hT') hξ v)

end DufetelleMath.MathematicalFinance
