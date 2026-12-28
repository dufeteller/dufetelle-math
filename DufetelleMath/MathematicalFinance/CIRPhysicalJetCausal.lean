/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPhysicalJetEquation
import DufetelleMath.MathematicalFinance.CIRCompensatedGaussianPhysicalSolveInitialInterval

/-! Causal agreement of paired resolutions on a band. -/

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

variable {ν rate t T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ) (htT : t ≤ T)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j true)]

local notation "F[" s "," w "]" => cirPhysicalJetSource ν rate j s w
local notation "H[" w "]" => cirPhysicalJetPivot ν rate j w
local notation "J[" w "]" => cirPhysicalJetMass ν rate j w
local notation "τ" => cirPhysicalJetTime t
local notation "R[" s "]" => cirBochnerFluxData_restrictHeavy (T := s) hν hr j

/-- The order-zero pair restricts whenever the two physical sources agree in the past. -/
def CIRPhysicalJetCausal (P : CIRPhysicalJetEquation ν rate j T)
    (Q : CIRPhysicalJetEquation ν rate j t) : Prop :=
  ∀ {B₀ B₁ : ℝ} (S : CIRPhysicalJetResolution hν hr P B₀ B₁)
    (U : CIRPhysicalJetResolution hν hr Q B₀ B₁)
    (f₀ : F[T,false]) (g₀ : F[t,false]) (f₁ : F[T,true]) (g₁ : F[t,true]),
    R[T] f₁ = f₀ → R[t] g₁ = g₀ →
    (f₀ : ℝ → H[false] × H[false]) =ᵐ[τ] g₀ →
    (f₁ : ℝ → H[true] × H[true]) =ᵐ[τ] g₁ →
    zeroTraceInitialIntervalRestriction htT J[false] (S.solve f₁).1 = (U.solve g₁).1 ∧
    zeroTraceInitialIntervalRestriction htT J[true] (S.solve f₁).2 = (U.solve g₁).2

variable {a b : ℝ} (ha : 0 < a) (hb : 1 ≤ b) (ξ : ℝ) (ht : 0 ≤ t)

/-- The compensated equations restrict on each band for every choice of the diagonal inverses. -/
theorem cirCompensatedJetEquation_causal :
    CIRPhysicalJetCausal hν hr j htT (cirCompensatedJetEquation hν hr ξ ha hb j (ht.trans htT))
      (cirCompensatedJetEquation hν hr ξ ha hb j ht) := by
  intro B₀ B₁ S U f₀ g₀ f₁ g₁ hf hg he₀ he₁
  let _ : ∀ w : Bool, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j w) :=
    fun w => cirEnergyMeasure_locallyFinite (zero_lt_one.trans hν) hr j w
  refine cirCompensatedGaussianPhysicalSolve_initialInterval ha.le hb hν hr ξ j ht htT
    f₀ g₀ he₀ f₁ g₁ he₁ (S.solve f₁).1 (U.solve g₁).1 (S.solve f₁).2 (U.solve g₁).2
    ?_ ?_ ?_ ?_ ?_ ?_
  · exact cirPhysicalJet_injective U.invLight
  · exact cirPhysicalJet_injective U.invHeavy
  · exact S.light _ _ hf
  · exact U.light _ _ hg
  · exact S.heavy _
  · exact U.heavy _

end DufetelleMath.MathematicalFinance
