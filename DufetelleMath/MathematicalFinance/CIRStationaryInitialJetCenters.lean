/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPhysicalJetCenters
import DufetelleMath.MathematicalFinance.CIRPhysicalJetCausal
import DufetelleMath.MathematicalFinance.CIRStationaryInitialPhysicalSolveInitialInterval
import DufetelleMath.MathematicalFinance.CIRStationaryInitialBandEquivalences
import DufetelleMath.MathematicalFinance.CIRStationaryInitialPricePhysicalSolveCenters

/-! Center independence and causality of physical solutions for the stationary initial law. -/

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

section Center

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate)
  [∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) false)]
  [∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) true)]

local notation "F[" w "]" => cirUniformFluxDataFamily (T := T) (zero_lt_one.trans hν) hr w
local notation "G[" j "," w "]" => cirPhysicalJetTimeGraph ν rate (j : ℝ) T w
local notation "S[" R "," f "," j "]" => ((R) j).solve ((f).val.val j)

variable {a b : ℝ} (ha : 0 < a) (hb : 1 ≤ b) (ξ : ℝ) (hT : 0 ≤ T)
  (ρ : C(Icc (0 : ℝ) T,BoundedContinuousFunction ℝ ℝ))

/-- Center compatibility of the stationary light and ranked heavy solutions. -/
theorem cirStationaryInitialJetEquation_centered :
    CIRPhysicalJetCentered hν hr (fun j => cirStationaryInitialJetEquation ha hb hν hr ξ (j : ℝ) hT ρ) := by
  intro B₀ B₁ R f₀ f₁ hRestrict
  let g₀ (j : ℤ) : G[j,false] := (S[R,f₁,j]).1
  let g₁ (j : ℤ) : G[j,true] := (S[R,f₁,j]).2
  have hEq₀ (j : ℤ) := (R j).light _ _ (hRestrict j)
  have hEq₁ (j : ℤ) := (R j).heavy (f₁.val.val j)
  have hCenter₀ (j k : ℤ) : cirZeroTraceTimeGraph_changeCenter hν hr j k false (g₀ j) = g₀ k := by
    have hF := cirUniformFluxDataFamily_changeCenter_ae (T := T) (zero_lt_one.trans hν) hr false f₀ j k
    refine cirStationaryInitialPriceLightSolve_changeCenter ha.le hb hν hr hT ξ j k ρ (f₀.val.val j) (f₀.val.val k)
      (g₀ j) (g₀ k) (hF.mono fun _ e => e.1) (hF.mono fun _ e => e.2)
      ?_ ?_ ?_
    · exact cirPhysicalJet_injective (R k).invLight
    · exact hEq₀ j
    · exact hEq₀ k
  refine ⟨hCenter₀,?_⟩
  intro j k
  have hF := cirUniformFluxDataFamily_changeCenter_ae (T := T) (zero_lt_one.trans hν) hr true f₁ j k
  refine cirStationaryInitialPriceRankedHeavySolve_changeCenter ha.le hb hν hr hT ξ j k ρ (f₁.val.val j) (f₁.val.val k)
    (g₀ j) (g₀ k) (g₁ j) (g₁ k) (hCenter₀ j k) (hF.mono fun _ e => e.1) (hF.mono fun _ e => e.2)
    ?_ ?_ ?_
  · exact cirPhysicalJet_injective (R k).invHeavy
  · exact hEq₁ j
  · exact hEq₁ k

end Center

variable {ν rate t T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ) (htT : t ≤ T)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j true)]

variable {a b : ℝ} (ha : 0 < a) (hb : 1 ≤ b) (ξ : ℝ) (ht : 0 ≤ t)

/-- The stationary equations restrict on each band for every choice of the diagonal inverses. -/
theorem cirStationaryInitialJetEquation_causal
    (ρ : C(Icc (0 : ℝ) T,BoundedContinuousFunction ℝ ℝ))
    (ρ' : C(Icc (0 : ℝ) t,BoundedContinuousFunction ℝ ℝ))
    (hρ : ρ.comp (initialIntervalTimeInclusion htT) = ρ') :
    CIRPhysicalJetCausal hν hr j htT (cirStationaryInitialJetEquation ha hb hν hr ξ j (ht.trans htT) ρ)
      (cirStationaryInitialJetEquation ha hb hν hr ξ j ht ρ') := by
  intro B₀ B₁ S U f₀ g₀ f₁ g₁ hf hg he₀ he₁
  let : ∀ w : Bool, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j w) :=
    fun w => cirEnergyMeasure_locallyFinite (zero_lt_one.trans hν) hr j w
  refine cirStationaryInitialPhysicalSolve_initialInterval ha.le hb hν hr ξ j ht htT ρ ρ' hρ
    f₀ g₀ he₀ f₁ g₁ he₁ (S.solve f₁).1 (U.solve g₁).1 (S.solve f₁).2 (U.solve g₁).2
    ?_ ?_ ?_ ?_ ?_ ?_
  · exact cirPhysicalJet_injective U.invLight
  · exact cirPhysicalJet_injective U.invHeavy
  · exact S.light _ _ hf
  · exact U.light _ _ hg
  · exact S.heavy _
  · exact U.heavy _

end DufetelleMath.MathematicalFinance
