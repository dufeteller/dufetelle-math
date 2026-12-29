/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingInitialTiltJets
import DufetelleMath.MathematicalFinance.CIRMovingFeedbackJets
import DufetelleMath.MathematicalFinance.CIRMovingShiftPaths

/-! Independent price derivative bounds for the light diagonal, heavy diagonal and transferred rank load at every terminal date. -/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
namespace DufetelleMath.MathematicalFinance
open DufetelleMath.Analysis

attribute [local instance] cirMovingPrincipalFormGraphGroup cirMovingPrincipalFormGraphSpace
set_option backward.isDefEq.respectTransparency false

variable {ν rate a₀ a₁ r B T ξ : ℝ} (hν : 1 < ν) (hr : 0 < rate)
  (s : Icc (0:ℝ) T → CIRMovingSurfaceAt a₀ a₁ r)
  (d : ℤ → Icc (0:ℝ) T → CIRMovingDriftAt B) (hT : 0 ≤ T)
  (hT' : T ≤ cirMovingCommonDuration hν hr a₀ a₁ r B ξ)
local notation "Θ" => Icc (0:ℝ) T
local notation "Idx" => (Θ × ℤ)
local notation "τ" => fun z : Idx => volume.restrict (Ioc 0 z.1.val)
local notation "p[" z "]" => projIcc 0 (z).1.val (z).1.2.1
local notation "j₀" => fun z : Idx => z.2
local notation "d₀" => fun z : Idx => d z.2
local notation "R" => cirMovingPrincipalRadius hν hr a₀ a₁ r
local notation "L" => cirMovingCommonSpeed hν hr a₀ a₁ r B ξ
local notation "i[" z "]" => cirMovingInitialInclusion (z).1
local notation "s₀[" z "]" => s ∘ i[z]
local notation "d₁[" z "]" => d (z).2 ∘ i[z]
local notation "ht[" z "]" => (z).1.2.2.trans hT'

variable [∀ j : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j:ℝ) false)]
  [∀ j : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j:ℝ) true)]
  {n : ℕ}

local notation "a" => cirMovingJetTilt (T := T) hν hr a₀ a₁ r B ξ
local notation "ha" => fun z t => (cirMovingJetTilt_range hν hr s hT' z t).1
local notation "hb" => fun z t => (cirMovingJetTilt_range hν hr s hT' z t).2
local notation "hc" => continuous_cirMovingJetTilt (a₀ := a₀) (a₁ := a₁) (r := r)
  (B := B) (ξ := ξ) (T := T) hν hr
local notation "L₀[" z "," h "]" => cirMovingTranslatedLight hν hr (z).2 (s₀[z]) (d₁[z]) (ht[z]) h
local notation "L₁[" z "," h "]" => cirMovingTranslatedHeavy hν hr (z).2 (s₀[z]) (d₁[z]) (ξ := ξ) h
local notation "L₂[" z "," h "]" => cirMovingTranslatedRank hν hr (z).2 (s₀[z]) (d₁[z]) (ht[z]) h
local notation "Load[" z "," h "," b "]" => cirMovingTranslatedFlux (a₀ := a₀) (a₁ := a₁) (r := r)
  (ξ := ξ) hν hr (z).2 (d₁[z]) h b
local notation "Coef" => HasCIRMovingCoefficientJets (ν := ν) (rate := rate) s d ξ (n+1)

omit [∀ j : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j:ℝ) true)] in
theorem cirMovingInitialLight_jets (hf : Coef) :
    HasTimeOperatorJets τ (n+1)
      (fun z : Idx => fun h x => L₀[z,h] (p[z] x) - L₀[z,0] (p[z] x)) := by
  have hj := cirMovingJetCoefficients_reindex s d hf
  exact cirMovingShiftLightAt_jets hν hr j₀ τ cirMovingJetClock s d₀
    a hc ha hb L continuous_cirMovingJetClock hj

omit [∀ j : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j:ℝ) false)] in
include hT' in
theorem cirMovingInitialHeavy_jets (hf : Coef) :
    HasTimeOperatorJets τ n
      (fun z : Idx => fun h x => L₁[z,h] (p[z] x) - L₁[z,0] (p[z] x)) := by
  have hj := cirMovingJetCoefficients_reindex s d hf
  exact (cirMovingShiftLocalAt_jets hν hr j₀ true τ cirMovingJetClock s d₀
    a hc ha hb L continuous_cirMovingJetClock hj).of_le (Nat.le_succ n)

theorem cirMovingInitialRank_jets (hf : Coef) :
    HasTimeOperatorJets τ n (fun z : Idx => fun h x => L₂[z,h] (p[z] x)) := by
  have hj := cirMovingJetCoefficients_reindex s d hf
  exact (cirMovingShiftRankAt_jets hν hr j₀ true τ cirMovingJetClock s d₀
    a hc ha hb continuous_cirMovingJetClock hj).of_le (Nat.le_succ n)

end DufetelleMath.MathematicalFinance
