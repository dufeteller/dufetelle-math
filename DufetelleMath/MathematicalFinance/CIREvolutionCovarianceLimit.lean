/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRSpatialCovarianceFactor

/-! Strong convergence of the local heavy and full light zero-trace diagonals. -/

open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 320000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis DufetelleMath.MeasureTheory

attribute [local instance] cirUniformRankedHeavyGraphGroup cirUniformRankedHeavyGraphSpace

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (ξ j : ℝ)

local notation "μ[" w "]" => cirEnergyMeasure ν rate j w
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "V[" w "]" => cirPhysicalJetGraph ν rate j w
local notation "H[" w "]" => cirPhysicalJetPivot ν rate j w
local notation "W[" w "]" => cirPhysicalJetCoefficient ν rate j T w
local notation "B[" w "]" => (Lp ℝ ⊤ μ[w] : Type)
local notation "G[" w "]" => cirPhysicalJetTimeGraph ν rate j T w
local notation "Y[" w "]" => cirPhysicalJetDual ν rate j T w
local notation "M[" w "]" => ((Lp H[w] 2 τ : Type) →L[ℝ] (Lp H[w] 2 τ : Type))
local notation "m[" w "]" => lpTopMultiplier μ[w] 2
local notation "Q[" w "," l "]" => cirCovarianceTest hν hr j w l
local notation "J[" w "]" => cirPhysicalJetMass ν rate j w
local notation "F[" w "]" => cirCovarianceFlux hν hr j w
local notation "Heavy" => cirBochnerTranslatedSpatialForm hν hr ξ j true false
local notation "Light" => cirFullLinearizedBochnerSpatialForm hν hr ξ j

section HeavyWeight

variable [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j true)]

/-- Heavy-weight diagonal with a bounded multiplier on the time-space pivot. -/
noncomputable def cirHeavyEvolutionWithMultiplier (a D L σ q : W[true])
    (l : B[true]) (M : M[true]) : G[true] →L[ℝ] Y[true] :=
  zeroTraceEvolutionWithMultiplier J[true] (Heavy a D 0 L σ q 0) Q[true,l] F[true] M

theorem hasStrongTransposeLimit_cirPhysicalJetHeavyEvolution
    (a D L σ q : W[true]) (l : B[true]) (hL : ∀ᵐ t ∂τ, L t = l)
    (c : ℕ → W[true]) (M : M[true])
    (hM : HasStrongTransposeLimit (fun i => bochnerBilinearMixed (m[true]) (c i)) M) :
    HasStrongTransposeLimit (fun i => cirPhysicalJetHeavyEvolution hν hr ξ j a D (c i) L σ q)
      (cirHeavyEvolutionWithMultiplier hν hr ξ j a D L σ q l M) :=
  hasStrongTransposeLimit_zeroTraceEvolutionOfClass J[true]
    (fun i => Heavy a D (c i) L σ q 0) (Heavy a D 0 L σ q 0) Q[true,l] F[true]
    (m[true]) c M (fun i => cirHeavySpatialForm_sub_zero_covariance_ae hν hr ξ j a D (c i) L σ q l hL) hM

end HeavyWeight

section LightWeight

variable [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]

/-- Light-weight diagonal with the projected rank current removed from the unit flux. -/
noncomputable def cirFullLightEvolutionWithMultiplier (a D L q : W[false])
    (l : B[false]) (M : M[false]) : G[false] →L[ℝ] Y[false] :=
  zeroTraceEvolutionWithMultiplier J[false] (Light a D 0 L q) Q[false,l]
    (cirFullLightCovarianceFlux hν hr j) M

theorem hasStrongTransposeLimit_cirPhysicalJetLightEvolution
    (a D L q : W[false]) (l : B[false]) (hL : ∀ᵐ t ∂τ, L t = l)
    (c : ℕ → W[false]) (M : M[false])
    (hM : HasStrongTransposeLimit (fun i => bochnerBilinearMixed (m[false]) (c i)) M) :
    HasStrongTransposeLimit (fun i => cirPhysicalJetLightEvolution hν hr ξ j a D (c i) L q)
      (cirFullLightEvolutionWithMultiplier hν hr ξ j a D L q l M) :=
  hasStrongTransposeLimit_zeroTraceEvolutionOfClass J[false]
    (fun i => Light a D (c i) L q) (Light a D 0 L q) Q[false,l]
    (cirFullLightCovarianceFlux hν hr j) (m[false]) c M
    (fun i => cirLightSpatialForm_sub_zero_covariance_ae hν hr ξ j a D (c i) L q l hL) hM

end LightWeight

end DufetelleMath.MathematicalFinance
