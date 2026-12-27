/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPhysicalJetEquation
import DufetelleMath.MathematicalFinance.CIRCompensatedGaussianPairedPriceJets

/-! Simultaneous bounds on the selected two-weight solutions. -/

open MeasureTheory Set
open scoped ENNReal ContDiff

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 330000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

attribute [local instance] cirUniformRankedHeavyGraphGroup cirUniformRankedHeavyGraphSpace

variable {ι : Type*} {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j T : ι → ℝ)
  [∀ i, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j i) false)]
  [∀ i, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j i) true)]

local notation "F[" i "," w "]" => cirPhysicalJetSource ν rate (j i) (T i) w
local notation "O[" i "," w "," u "]" => cirPhysicalJetOrbit hν hr (j i) w u
local notation "Q[" i "," w "," f "]" => cirPhysicalJetSourceOrbit hν hr (j i) w f
local notation "S[" R "," f "," i "," x "]" => ((R) i).solve ((f) i x)

/-- A budget for all derivatives through order n of a translated orbit at zero. -/
def HasPhysicalOrbitBound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (n : ℕ) (u : ℝ → E) (B : ℝ) : Prop :=
  ContDiff ℝ n u ∧ ∀ k ≤ n, ‖iteratedDeriv k u 0‖ ≤ B

/-- Uniformity over arbitrary families of durations and bands for all compatible flux inputs. -/
def CIRPhysicalJetEstimates (n : ℕ)
    (P : ∀ i, CIRPhysicalJetEquation ν rate (j i) (T i)) : Prop :=
  ∀ {B₀ B₁ : ℝ} (_ : 0 ≤ B₀) (_ : 0 ≤ B₁) (R : ∀ i, CIRPhysicalJetResolution hν hr (P i) B₀ B₁)
    {X : ι → Type} (data : ∀ i, X i → ℝ)
    (f₀ : ∀ i, X i → F[i,false]) (f₁ : ∀ i, X i → F[i,true]),
    (∀ i x, 0 ≤ data i x) →
    (∀ i x, cirBochnerFluxData_restrictHeavy hν hr (j i) (f₁ i x) = f₀ i x) →
    (∀ i x, HasPhysicalOrbitBound (n+1) Q[i,false,f₀ i x] (data i x)) →
    (∀ i x, HasPhysicalOrbitBound n Q[i,true,f₁ i x] (data i x)) →
    ∃ B : ℝ, 0 ≤ B ∧ ∀ i x,
      HasPhysicalOrbitBound (n+1) O[i,false,(S[R,f₁,i,x]).1] (B*data i x) ∧
      HasPhysicalOrbitBound n O[i,true,(S[R,f₁,i,x]).2] (B*data i x)

variable {a b ξ : ℝ} (ha : 0 < a) (hb : 1 ≤ b) (hξ : 0 < ξ) (hT : ∀ i, 0 ≤ T i)

include hξ in
/-- The selected compensated resolutions satisfy a common bound in every finite order. -/
theorem cirCompensatedJetEquation_estimates (n : ℕ) :
    CIRPhysicalJetEstimates hν hr j T n
      (fun i => cirCompensatedJetEquation hν hr ξ ha hb (j i) (hT i)) := by
  intro B₀ B₁ hB₀ hB₁ R X data f₀ f₁ hData hMatch hFlux₀ hFlux₁
  refine exists_cirCompensatedGaussianPairedPriceJets hν hr ξ j T ha hb hT (X := X) hξ n data f₀ f₁
    (fun i x => (S[R,f₁,i,x]).1) (fun i x => (S[R,f₁,i,x]).2) hB₀ hB₁ hData ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact hFlux₀
  · exact hFlux₁
  · exact fun i => (R i).invLight
  · exact fun i => (R i).invHeavy
  · exact fun i => (R i).boundLight
  · exact fun i => (R i).boundHeavy
  · exact fun i x => (R i).light _ _ (hMatch i x)
  · exact fun i x => (R i).heavy (f₁ i x)

end DufetelleMath.MathematicalFinance
