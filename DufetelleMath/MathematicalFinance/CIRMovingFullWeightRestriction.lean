/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingPhysicalRestriction
import DufetelleMath.MathematicalFinance.CIRMovingWeightRestriction
import DufetelleMath.MathematicalFinance.CIRMovingFullRank

/-! Reconstruction of the light graph from the heavy solution for general loads. -/
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance
open DufetelleMath.Analysis

attribute [local instance] cirMovingPrincipalFormGraphGroup cirMovingPrincipalFormGraphSpace

variable {ν rate a₀ a₁ r B ξ T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℤ)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j:ℝ) false)]
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j:ℝ) true)]
  (s : Icc (0:ℝ) T → CIRMovingSurfaceAt a₀ a₁ r)
  (d : Icc (0:ℝ) T → CIRMovingDriftAt B) (hT : 0 ≤ T)
  (hT' : T ≤ cirMovingCommonDuration hν hr a₀ a₁ r B ξ)

local notation "τ" => volume.restrict (Ioc (0:ℝ) T)
local notation "Θ" => Icc (0:ℝ) T
local notation "μ[" b "]" => cirEnergyMeasure ν rate (j:ℝ) b
local notation "V[" b "]" => (cirClosedEnergyGraph ν rate (μ[b]) : Type)
local notation "X[" b "]" => (Lp (V[b]) 2 τ)
local notation "Y[" b "]" => (Lp ((V[b]) →L[ℝ] ℝ) 2 τ)
local notation "J[" b "]" => hilbertPivotMass (cirClosedEnergyGraph_component ν rate (μ[b]) 0)
local notation "G[" b "]" => zeroTraceTimeGraph (μ := τ) (J[b]) 0
local notation "test[" b "]" => cirInteriorTestOnGraph ν rate (μ[b])
local notation "T₀[" v "]" => test[false] v
local notation "T₁[" v "]" => test[true] (cirHeavyDividedInteriorTest v)
local notation "Q" => cirClosedEnergyGraph_restrictMeasure ν rate ENNReal.one_ne_top
  (cirMovingWeight_le hν hr (j:ℝ))
local notation "A" => cirMovingLightLocalPath hν hr j s d (ξ := ξ)
local notation "F" => cirMovingFullRankPath hν hr j s d hT' false
local notation "B₁" => cirMovingHeavyForm hν hr j s d hT'
local notation "F₁" => cirMovingFullRankPath hν hr j s d hT' true
local notation "R" => cirMovingPrincipalRadius hν hr a₀ a₁ r
local notation "L" => cirMovingCommonSpeed hν hr a₀ a₁ r B ξ

theorem cirMovingFullRankPaths_dividedTest (t : Θ) (u : V[false]) (v : cirInteriorTests) :
    F t u (T₀[v]) = F₁ t u (T₁[v]) := by
  have ht := cirMovingCommonTilt_range hν hr (s t) t.2.1 (t.2.2.trans hT')
  exact cirMovingPhysicalRankLoad_dividedTest hν hr (j:ℝ) (s t) (d t) (R-L*t)
    ht.2.2.2 (cirMovingPhysicalDeviation hν hr j s hT' t u) v

def HasCIRMovingFullWeightRestriction : Prop :=
  ∀ (f : Y[false]) (g : Y[true]) (x : X[false]) (u : G[true]),
    CIRMovingCompatibleLoads j f g → IsForcedOrbitSolution hT (J[true]) B₁ F₁ g x u →
    ∃ w : G[false], IsForcedOrbitSolution hT (J[false]) A F f x w ∧
      w.val.1 = (Q).compLpL 2 τ u.val.1

theorem cirMovingFullWeightRestriction (h : HasCIRMovingPricePath s d) :
    HasCIRMovingFullWeightRestriction hν hr j s d hT hT' := by
  intro f g x u hs hu
  have hd : ∃ v : ℕ → cirInteriorTests, DenseRange (fun n => T₀[v n]) :=
    exists_dense_cirInteriorTest_sequence ν rate (μ[false])
  let v := Classical.choose hd
  let v₀ (n : ℕ) := T₀[v n]
  let v₁ (n : ℕ) := T₁[v n]
  have hv : DenseRange v₀ := Classical.choose_spec hd
  have hm (n : ℕ) (u : V[true]) : J[false] (Q u) (v₀ n) = J[true] u (v₁ n) :=
    (cirHeavyPivotMass_dividedTest hν hr (j:ℝ) u (v n)).symm
  exact exists_forcedOrbitRestriction hT Q (J[false]) (J[true]) A B₁ F F₁
    (continuous_cirMovingLightLocalPath_apply hν hr j s d hT hT' h)
    (continuous_cirMovingFullRankPath_apply hν hr j s d hT hT' false h)
    (norm_cirMovingLightLocalPath_le hν hr j s d hT')
    (norm_cirMovingFullRankPath_le hν hr j s d hT' false)
    f g x u hu v₀ v₁ hv hm
    (fun n t w => cirMovingLocalPaths_dividedTest hν hr j s d hT' t w (v n))
    (fun n t w => cirMovingFullRankPaths_dividedTest hν hr j s d hT' t w (v n))
    (fun n => hs (v n))

end DufetelleMath.MathematicalFinance
