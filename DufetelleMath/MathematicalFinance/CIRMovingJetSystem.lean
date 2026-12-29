/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPhysicalOperatorJets
import DufetelleMath.MathematicalFinance.CIRMovingJetBase
import DufetelleMath.MathematicalFinance.CIRMovingGraphTranslation
import DufetelleMath.MathematicalFinance.CIRPhysicalJetSystem

/-! Reduction of the higher physical jet system to uniform estimates on the five shifted operators. -/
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

attribute [local instance] cirUniformRankedHeavyGraphGroup cirUniformRankedHeavyGraphSpace
  cirPhysicalJetTimeGroup cirPhysicalJetTimeSpace

local notation "Idx" => (Θ × ℤ)
local notation "Paths[" z "]" => CIRPhysicalJetPaths ν rate ((z).2:ℝ) (z).1.val

def IsCIRMovingTranslatedFamily (W : ∀ z : Idx, Paths[z]) : Prop :=
  ∀ z : Idx, IsCIRMovingTranslatedPair hν hr z.2 (s ∘ i[z.1]) (d z.2 ∘ i[z.1]) z.1.2.1
      (z.1.2.2.trans hT') (W z)

def HasCIRMovingOperatorJets (n : ℕ) : Prop :=
  ∃ W : ∀ z : Idx, Paths[z], HasCIRPhysicalOperatorJets (ν := ν) (rate := rate)
    (fun z : Idx => (z.2:ℝ)) (fun z => z.1.val) n W ∧ IsCIRMovingTranslatedFamily hν hr s d hT' W

def HasCIRMovingJetSystem (n : ℕ) : Prop :=
  ∃ P : ∀ t : Θ, ∀ j : ℤ, Sys[t,j], IsCIRMovingJetFamily hν hr s d hT' P ∧
    CIRPhysicalJetSystem hν hr T n P

theorem exists_cirMovingJetSystem_of_operatorJets {n : ℕ}
    (hbase : HasCIRMovingJetBase hν hr s d hT')
    (hjets : HasCIRMovingOperatorJets hν hr s d hT' n) :
    HasCIRMovingJetSystem hν hr s d hT' n := by
  let P := Classical.choose hbase
  let W := Classical.choose hjets
  have hp := Classical.choose_spec hbase
  have hw := Classical.choose_spec hjets
  refine ⟨P,hp.1,⟨|K₀|,|K₁|,abs_nonneg _,abs_nonneg _,hp.2.1⟩,hp.2.2.1,hp.2.2.2,?_⟩
  exact cirPhysicalJetEstimates_of_operatorJets hν hr (fun z : Idx => (z.2:ℝ)) (fun z => z.1.val)
    (fun z => P z.1 z.2) W
    (fun z => cirMovingGraphTranslation hν hr z.2 (s ∘ i[z.1]) (d z.2 ∘ i[z.1]) z.1.2.1
      (z.1.2.2.trans hT') (P := P z.1 z.2) (hp.1 z.1 z.2) (W := W z) (hw.2 z)) hw.1

end DufetelleMath.MathematicalFinance
