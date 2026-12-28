/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingExtendedInverse
import DufetelleMath.MathematicalFinance.CIRMovingHeavyCausal

open MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance
open DufetelleMath.Analysis
open private causal_of_bound from DufetelleMath.MathematicalFinance.CIRMovingHeavyCausal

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

variable (s : Icc (0 : ℝ) T → CIRMovingSurfaceAt a₀ a₁ r)
  (d : Icc (0 : ℝ) T → CIRMovingDriftAt B) (hT : 0 ≤ T)
  (hT' : T ≤ cirMovingCommonDuration hν hr a₀ a₁ r B ξ)

local notation "A" => cirMovingLightPath hν hr j s d hT'
local notation "K" => cirMovingExtendedBudget hν hr a₀ a₁ r B ξ
local notation "C" => cirMovingExtendedInverseBudget hν hr a₀ a₁ r B ξ

/-- The norm on any initial interval is controlled solely by the
restricted source. In particular sources agreeing there give the same
two restricted coordinates, state and time derivative. -/
def CIRMovingExtendedInitialBound : Prop :=
    ∀ (E : zeroTraceTimeGraph (μ := τ) J 0 ≃L[ℝ] Lp Y 2 τ)
    (_he : IsOrbitEvolution hT J A E) {t : ℝ} (_ht : 0 ≤ t) (htT : t ≤ T) (F : Lp Y 2 τ),
    ‖zeroTraceInitialIntervalRestriction htT J (E.symm F)‖ ≤
      C*‖initialIntervalLpRestriction Y htT F‖

theorem cirMovingExtendedInverse_initial_bound (hξ : 0 < ξ) (h : HasCIRMovingPricePath s d) :
    CIRMovingExtendedInitialBound hν hr j s d hT hT' := by
  intro E he t ht htT F
  let i : Icc (0:ℝ) t → Icc (0:ℝ) T := fun x => ⟨x.1,x.2.1,x.2.2.trans htT⟩
  have hi : Continuous i := continuous_subtype_val.subtype_mk _
  have g : HasCIRMovingPricePath (s ∘ i) (d ∘ i) :=
    ⟨fun x => (h.variance x).comp hi, fun x => (h.correlation x).comp hi,
      fun x => (h.drift x).comp hi, fun x => (h.transport x).comp hi,
      fun x y => h.score (i x) (i y)⟩
  have hex := exists_cirMovingExtendedInverse hν hr j (s ∘ i) (d ∘ i) ht
    (htT.trans hT') hξ g
  let D := Classical.choose hex
  have hd := (Classical.choose_spec hex).1
  have hn := (Classical.choose_spec hex).2
  let A₁ := cirMovingLightPath hν hr j (s ∘ i) (d ∘ i) (htT.trans hT')
  have hp := orbitEvolution_inverse_restriction hT ht htT J A A₁ E D he hd (fun _ => rfl) F
  exact (congrArg norm hp).le.trans (hn _)

def CIRMovingExtendedCausal : Prop :=
    ∀ (E : zeroTraceTimeGraph (μ := τ) J 0 ≃L[ℝ] Lp Y 2 τ)
    (_he : IsOrbitEvolution hT J A E) {t : ℝ} (_ht : 0 ≤ t) (htT : t ≤ T) (F G : Lp Y 2 τ)
    (_hfg : initialIntervalLpRestriction Y htT F = initialIntervalLpRestriction Y htT G),
    zeroTraceInitialIntervalRestriction htT J (E.symm F) =
      zeroTraceInitialIntervalRestriction htT J (E.symm G)

theorem cirMovingExtendedInverse_causal (hξ : 0 < ξ) (h : HasCIRMovingPricePath s d) :
    CIRMovingExtendedCausal hν hr j s d hT hT' := by
  intro E he t ht htT F G hfg
  exact causal_of_bound ((zeroTraceInitialIntervalRestriction htT J).comp
    E.symm.toContinuousLinearMap) (initialIntervalLpRestriction Y htT)
    (cirMovingExtendedInverse_initial_bound hν hr j s d hT hT' hξ h E he ht htT) hfg

end DufetelleMath.MathematicalFinance
