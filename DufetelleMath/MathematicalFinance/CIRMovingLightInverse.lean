/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingLightSolution
import DufetelleMath.MathematicalFinance.CIRMovingExtendedCausal

/-! A causal uniformly bounded linear solution map for the original
centered light equation at order zero, on the moving time window. -/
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
variable (s : Icc (0 : ℝ) T → CIRMovingSurfaceAt a₀ a₁ r)
  (d : Icc (0 : ℝ) T → CIRMovingDriftAt B) (hT : 0 ≤ T)
  (hT' : T ≤ cirMovingCommonDuration hν hr a₀ a₁ r B ξ)

local notation "A" => cirMovingLightPath hν hr j s d hT'
local notation "D" => cirMovingTestPath hν hr j s hT'
local notation "W" => cirConstantMarginalGraph hν hr (j : ℝ) false
local notation "Q" => cirConstantMarginalProjection hν hr (j : ℝ) false
local notation "Θ" => Icc (0:ℝ) T
local notation "π₀" => projIcc 0 T hT
local notation "G" => zeroTraceTimeGraph (μ := τ) J 0
local notation "K" => cirMovingExtendedInverseBudget hν hr a₀ a₁ r B ξ
local notation "Sol" => IsCIRMovingLightSolution hν hr j s d hT hT'
local notation "Src" => IsCIRMovingCenteredLoad hν hr j s hT hT'

/-- The extension is defined on the entire source space. On centered
sources it solves the original equation and is unique in the centered
class. The estimate and causality concern both graph coordinates. -/
def HasCIRMovingLightInverse : Prop :=
  ∃ L₀ : Lp Y 2 τ →L[ℝ] G,
    (∀ f, ‖L₀ f‖ ≤ K*‖f‖) ∧
    (∀ f, Src f → Sol f (L₀ f) ∧ ∀ g, Sol f g → g = L₀ f) ∧
    (∀ {t : ℝ} (_ht : 0 ≤ t) (htT : t ≤ T) (f : Lp Y 2 τ),
      ‖zeroTraceInitialIntervalRestriction htT J (L₀ f)‖ ≤
        K*‖initialIntervalLpRestriction Y htT f‖) ∧
    (∀ {t : ℝ} (_ht : 0 ≤ t) (htT : t ≤ T) (f g : Lp Y 2 τ),
      initialIntervalLpRestriction Y htT f = initialIntervalLpRestriction Y htT g →
        zeroTraceInitialIntervalRestriction htT J (L₀ f) =
          zeroTraceInitialIntervalRestriction htT J (L₀ g))

theorem exists_cirMovingLightInverse (hξ : 0 < ξ) (h : HasCIRMovingPricePath s d)
    (hc : HasCIRMovingCovariance s d ν rate ξ) :
    HasCIRMovingLightInverse hν hr j s d hT hT' := by
  have hex := exists_cirMovingExtendedInverse hν hr j s d hT hT' hξ h
  let E := Classical.choose hex
  have he : IsOrbitEvolution hT J A E := (Classical.choose_spec hex).1
  refine ⟨E.symm.toContinuousLinearMap,(Classical.choose_spec hex).2,?_,?_,?_⟩
  · intro f hf
    refine ⟨cirMovingLightSolution_of_load hν hr j s d hT hT' hξ hc E he f hf,?_⟩
    intro g hg
    have eg := (cirMovingLightSolution_iff hν hr j s d hT hT' E he f g hg.1).mp hg
    exact E.injective (eg.trans (E.apply_symm_apply f).symm)
  · intro t ht htT f
    exact cirMovingExtendedInverse_initial_bound hν hr j s d hT hT' hξ h E he ht htT f
  · intro t ht htT f g hfg
    exact cirMovingExtendedInverse_causal hν hr j s d hT hT' hξ h E he ht htT f g hfg

end DufetelleMath.MathematicalFinance
