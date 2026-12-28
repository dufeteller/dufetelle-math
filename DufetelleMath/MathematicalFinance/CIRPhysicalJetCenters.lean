/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPhysicalJetEquation

/-! Center independence of the paired graph solutions for compatible flux data. -/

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

local notation "F[" w "]" => cirUniformFluxDataFamily (T := T) (zero_lt_one.trans hν) hr w
local notation "G[" j "," w "]" => cirPhysicalJetTimeGraph ν rate (j : ℝ) T w
local notation "S[" R "," f "," j "]" => ((R) j).solve ((f).val.val j)

/-- Any bandwise choice of the inverses respects the center changes of the physical data. -/
def CIRPhysicalJetCentered (P : ∀ j : ℤ, CIRPhysicalJetEquation ν rate (j : ℝ) T) : Prop :=
  ∀ {B₀ B₁ : ℝ} (R : ∀ j, CIRPhysicalJetResolution hν hr (P j) B₀ B₁)
    (f₀ : F[false]) (f₁ : F[true]),
    (∀ j : ℤ, cirBochnerFluxData_restrictHeavy hν hr (j : ℝ) (f₁.val.val j) = f₀.val.val j) →
    (∀ j k : ℤ, cirZeroTraceTimeGraph_changeCenter hν hr j k false (S[R,f₁,j]).1 = (S[R,f₁,k]).1) ∧
    (∀ j k : ℤ, cirZeroTraceTimeGraph_changeCenter hν hr j k true (S[R,f₁,j]).2 = (S[R,f₁,k]).2)

variable {a b : ℝ} (ha : 0 < a) (hb : 1 ≤ b) (ξ : ℝ) (hT : 0 ≤ T)

/-- Center compatibility of the compensated Gaussian light and ranked heavy solutions. -/
theorem cirCompensatedJetEquation_centered :
    CIRPhysicalJetCentered hν hr (fun j => cirCompensatedJetEquation hν hr ξ ha hb (j : ℝ) hT) := by
  intro B₀ B₁ R f₀ f₁ hRestrict
  let g₀ (j : ℤ) : G[j,false] := (S[R,f₁,j]).1
  let g₁ (j : ℤ) : G[j,true] := (S[R,f₁,j]).2
  have hEq₀ (j : ℤ) := (R j).light _ _ (hRestrict j)
  have hEq₁ (j : ℤ) := (R j).heavy (f₁.val.val j)
  have hCenter₀ (j k : ℤ) : cirZeroTraceTimeGraph_changeCenter hν hr j k false (g₀ j) = g₀ k := by
    have hF := cirUniformFluxDataFamily_changeCenter_ae (T := T) (zero_lt_one.trans hν) hr false f₀ j k
    refine cirCompensatedGaussianLightSolve_changeCenter ha.le hb hν hr hT ξ j k (f₀.val.val j) (f₀.val.val k)
      (g₀ j) (g₀ k) (hF.mono fun _ e => e.1) (hF.mono fun _ e => e.2)
      ?_ ?_ ?_
    · exact cirPhysicalJet_injective (R k).invLight
    · exact hEq₀ j
    · exact hEq₀ k
  refine ⟨hCenter₀,?_⟩
  intro j k
  have hF := cirUniformFluxDataFamily_changeCenter_ae (T := T) (zero_lt_one.trans hν) hr true f₁ j k
  refine cirCompensatedGaussianRankedHeavySolve_changeCenter ha.le hb hν hr hT ξ j k (f₁.val.val j) (f₁.val.val k)
    (g₀ j) (g₀ k) (g₁ j) (g₁ k) (hCenter₀ j k) (hF.mono fun _ e => e.1) (hF.mono fun _ e => e.2)
    ?_ ?_ ?_
  · exact cirPhysicalJet_injective (R k).invHeavy
  · exact hEq₁ j
  · exact hEq₁ k

end DufetelleMath.MathematicalFinance
