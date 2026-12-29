/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingJetSystem
import DufetelleMath.MathematicalFinance.CIRMovingInitialTiltJets

/-! The base graph operators supply the fixed parts of both translated diagonals, without choosing any inverse again. -/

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

local notation "Ts" => fun z : Idx => z.1.val
local notation "Tp" => fun z : Idx => z.1.2.1
local notation "J[" b "]" => fun z : Idx => cirPhysicalJetMass ν rate (z.2:ℝ) b
local notation "A" => fun z : Idx => fun h => L₀[z,h]
local notation "C" => fun z : Idx => fun h => L₁[z,h]
local notation "D[" b "]" => fun z : Idx => fun h => Load[z,h,b]
local notation "F" => fun z : Idx => fun h => L₂[z,h]
local notation "Sys[" t "," j "]" => CIRPhysicalJetEquation ν rate (j:ℝ) (t).val

variable (P : ∀ t : Icc (0:ℝ) T, ∀ j : ℤ, CIRPhysicalJetEquation ν rate (j:ℝ) t.val)
  (hp : IsCIRMovingJetFamily hν hr s d hT' P)
local notation "E₀[" z "]" => (P (z).1 (z).2).light
local notation "E₁[" z "]" => (P (z).1 (z).2).heavy

include hp in
theorem cirMovingInitialLight_at_zero (z : Idx) (u : cirPhysicalJetTimeGraph ν rate (z.2:ℝ) z.1.val false) :
    E₀[z] u =ᵐ[τ z] fun x => u.val.2 x + L₀[z,0] (p[z] x) (u.val.1 x) := by
  refine ((hp z.1 z.2).1 u).trans (ae_of_all _ fun x => ?_)
  exact congrArg (u.val.2 x + ·)
    (cirMovingTranslatedLight_zero hν hr z.2 (s₀[z]) (d₁[z]) (ht[z]) (p[z] x) (u.val.1 x)).symm

include hp in
theorem cirMovingInitialHeavy_at_zero (z : Idx) (u : cirPhysicalJetTimeGraph ν rate (z.2:ℝ) z.1.val true) :
    E₁[z] u =ᵐ[τ z] fun x => u.val.2 x + L₁[z,0] (p[z] x) (u.val.1 x) := by
  refine ((hp z.1 z.2).2.1 u).trans (ae_of_all _ fun x => ?_)
  exact congrArg (u.val.2 x + ·)
    (cirMovingTranslatedHeavy_zero hν hr z.2 (s₀[z]) (d₁[z]) (ht[z]) (p[z] x) (u.val.1 x)).symm

end DufetelleMath.MathematicalFinance
