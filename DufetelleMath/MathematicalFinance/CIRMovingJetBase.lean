/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingJetFamily
import DufetelleMath.MathematicalFinance.CIRMovingJetCenters
import DufetelleMath.MathematicalFinance.CIRMovingJetCausal
import DufetelleMath.MathematicalFinance.CIRPhysicalJetSystem

/-! The first three requirements of the physical jet system on
the family of moving equations. The price-orbit estimate is separate. -/
open MeasureTheory Set TopologicalSpace
open scoped ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance
open DufetelleMath.Analysis

variable {ν rate a₀ a₁ r B T ξ : ℝ} (hν : 1 < ν) (hr : 0 < rate)
  [∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i:ℝ) false)]
  [∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i:ℝ) true)]
  (s : Icc (0:ℝ) T → CIRMovingSurfaceAt a₀ a₁ r)
  (d : ℤ → Icc (0:ℝ) T → CIRMovingDriftAt B) (hT : 0 ≤ T)
  (hT' : T ≤ cirMovingCommonDuration hν hr a₀ a₁ r B ξ)
local notation "Θ" => Icc (0:ℝ) T
local notation "U" => BoundedContinuousFunction ℝ ℝ
local notation "K₀" => cirMovingFullLightBudget hν hr a₀ a₁ r B ξ
local notation "K₁" => cirMovingHeavyInverseBudget hν hr a₀ a₁ r B ξ
local notation "i[" t "]" => cirMovingInitialInclusion t
local notation "Sys[" t "," j "]" => CIRPhysicalJetEquation ν rate (j:ℝ) (t).val

def HasCIRMovingJetBase : Prop :=
  ∃ P : ∀ t : Θ, ∀ j : ℤ, Sys[t,j], IsCIRMovingJetFamily hν hr s d hT' P ∧
    (∀ t j, Nonempty (CIRPhysicalJetResolution hν hr (P t j) |K₀| |K₁|)) ∧
    (∀ t, CIRPhysicalJetCentered hν hr (P t)) ∧
    (∀ (t u : Θ) (htu : t.val ≤ u.val) (j : ℤ),
      CIRPhysicalJetCausal hν hr (j:ℝ) htu (P u j) (P t j))

include hT in
theorem exists_cirMovingJetBase (hξ : 0 < ξ)
    (h : ∀ j, HasCIRMovingPricePath s (d j))
    (hc : ∀ j, HasCIRMovingCovariance s (d j) ν rate ξ)
    (hd : ∀ j k t, CIRMovingRelatedDrifts j k (d j t) (d k t))
    (a D : C(Θ,U)) (ha : ∀ t x, a t x = (s t).a x) (hD : ∀ j t x, D t x = (d j t).D x) :
    HasCIRMovingJetBase hν hr s d hT' := by
  have hex := exists_cirMovingJetFamily hν hr s d hT hT' hξ h hc a D ha hD
  let P := Classical.choose hex
  have hp := (Classical.choose_spec hex).1
  refine ⟨P,hp,(Classical.choose_spec hex).2,?_,?_⟩
  · intro t
    exact cirMovingJetCentered hν hr (s ∘ i[t]) (fun j => d j ∘ i[t]) t.2.1 (t.2.2.trans hT')
      (fun j k z => hd j k (i[t] z)) (P := P t) (hp t)
  · intro t u htu j
    exact cirMovingJetCausal hν hr j (s ∘ i[u]) (d j ∘ i[u]) u.2.1 (u.2.2.trans hT')
      t.2.1 htu (P := P u j) (P' := P t j) (hp u j) (hp t j)

end DufetelleMath.MathematicalFinance
