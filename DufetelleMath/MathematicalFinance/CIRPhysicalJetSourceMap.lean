/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPhysicalJetEstimates
import DufetelleMath.MathematicalFinance.CIRPhysicalJetCenters

/-! Uniform solution bounds over all durations, centers and data. -/

open MeasureTheory Set
open scoped ENNReal ContDiff

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 420000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

attribute [local instance] cirUniformRankedHeavyGraphGroup cirUniformRankedHeavyGraphSpace

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate)
  [∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) false)]
  [∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) true)]

/-- Compatible pairs of physical fluxes at one weight, before adjoining their higher jets. -/
noncomputable abbrev cirJetFluxFamily (w : Bool)
    [∀ j : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j : ℝ) w)] : Type :=
  ↥(cirUniformFluxDataFamily (T := T) (zero_lt_one.trans hν) hr w)

/-- Band evaluation of the underlying flux. -/
noncomputable abbrev cirJetFluxAt (w : Bool)
    [∀ j : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j : ℝ) w)]
    (f : cirJetFluxFamily (T := T) hν hr w) (j : ℤ) : cirPhysicalJetSource ν rate j T w :=
  f.val.val j

local notation "K[" s "," w "]" => cirJetFluxFamily (T := s) hν hr w
local notation "F[" w "," f "," j "]" => cirJetFluxAt hν hr w f j
local notation "U[" R "," f "," j "]" => ((R) j).solve F[true,f,j]
local notation "O[" j "," w "," u "]" => cirPhysicalJetOrbit hν hr (j : ℝ) w u
local notation "Q[" j "," w "," f "]" => cirPhysicalJetSourceOrbit hν hr (j : ℝ) w f

section
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Compatibility, linearity and input orbit estimates required of the physical source space. -/
def CIRPhysicalJetSources (n : ℕ) (f₀ : X → K[T,false]) (f₁ : X → K[T,true]) : Prop :=
  (∀ x (j : ℤ), cirBochnerFluxData_restrictHeavy hν hr j F[true,f₁ x,j] = F[false,f₀ x,j]) ∧
  (∀ j : ℤ, IsLinearMap ℝ (fun x => F[true,f₁ x,j])) ∧
  (∀ x (j : ℤ), HasPhysicalOrbitBound (n+1) Q[j,false,F[false,f₀ x,j]] ‖x‖) ∧
  (∀ x (j : ℤ), HasPhysicalOrbitBound n Q[j,true,F[true,f₁ x,j]] ‖x‖)

/-- Bounds for the pair selected on all price centers at a fixed duration. -/
def CIRPhysicalJetMapBound (n : ℕ) {P : ∀ j : ℤ, CIRPhysicalJetEquation ν rate (j : ℝ) T}
    {B₀ B₁ : ℝ} (R : ∀ j, CIRPhysicalJetResolution hν hr (P j) B₀ B₁)
    (f₁ : X → K[T,true]) (B : ℝ) : Prop :=
  ∀ (j : ℤ) x, HasPhysicalOrbitBound (n+1) O[j,false,(U[R,f₁ x,j]).1] (B*‖x‖) ∧
    HasPhysicalOrbitBound n O[j,true,(U[R,f₁ x,j]).2] (B*‖x‖)

end

/-- Select the common constant before fixing a duration or a price band. -/
theorem exists_cirPhysicalJetMapBound {ι : Type} (t : ι → ℝ) (n : ℕ)
    (P : ∀ i, ∀ j : ℤ, CIRPhysicalJetEquation ν rate (j : ℝ) (t i))
    (he : CIRPhysicalJetEstimates hν hr (fun p : ι × ℤ => (p.2 : ℝ)) (fun p => t p.1) n
      (fun p => P p.1 p.2))
    {B₀ B₁ : ℝ} (hB₀ : 0 ≤ B₀) (hB₁ : 0 ≤ B₁)
    (R : ∀ i j, CIRPhysicalJetResolution hν hr (P i j) B₀ B₁)
    {X : ι → Type} [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℝ (X i)]
    (f₀ : ∀ i, X i → K[t i,false]) (f₁ : ∀ i, X i → K[t i,true])
    (hf : ∀ i, CIRPhysicalJetSources hν hr n (f₀ i) (f₁ i)) :
    ∃ B, 0 ≤ B ∧ ∀ i, CIRPhysicalJetMapBound hν hr n (P := P i) (R i) (f₁ i) B := by
  have H := @he B₀ B₁ hB₀ hB₁ (fun p => R p.1 p.2) (fun p => X p.1) (fun _ x => ‖x‖)
    (fun p x => F[false,f₀ p.1 x,p.2]) (fun p x => F[true,f₁ p.1 x,p.2])
    (fun _ x => norm_nonneg x) (fun p x => (hf p.1).1 x p.2)
    (fun p x => (hf p.1).2.2.1 x p.2) (fun p x => (hf p.1).2.2.2 x p.2)
  exact ⟨H.choose,H.choose_spec.1,fun i j x => H.choose_spec.2 (i,j) x⟩

end DufetelleMath.MathematicalFinance
