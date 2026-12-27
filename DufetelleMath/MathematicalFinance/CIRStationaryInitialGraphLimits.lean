/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRStationaryInitialDiagonalLimits
import DufetelleMath.MathematicalFinance.CIRPairedGraphLimit

/-! Passage to the paired physical graph equations on a stationary band. -/

open Filter MeasureTheory Set
open scoped ENNReal Topology

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 320000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis DufetelleMath.MeasureTheory

attribute [local instance] cirUniformRankedHeavyGraphGroup cirUniformRankedHeavyGraphSpace

variable {a b ν rate T : ℝ} (ha : 0 < a) (hb : 1 ≤ b) (hν : 1 < ν) (hr : 0 < rate) (ξ j : ℝ) (hT : 0 ≤ T)

local notation "μ[" w "]" => cirEnergyMeasure ν rate j w
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "H[" w "]" => cirPhysicalJetPivot ν rate j w
local notation "G[" w "]" => cirPhysicalJetTimeGraph ν rate j T w
local notation "Y[" w "]" => cirPhysicalJetDual ν rate j T w
local notation "M[" w "]" => ((Lp H[w] 2 τ : Type) →L[ℝ] (Lp H[w] 2 τ : Type))
local notation "F[" w "]" => cirPhysicalJetSource ν rate j T w
local notation "Corr" => C(Icc (0 : ℝ) T, BoundedContinuousFunction ℝ ℝ)
local notation "K[" r "]" => cirBoundedStationaryCovariancePath (ν := ν) (rate := rate) a ξ r
local notation "P[" r "]" => cirStationaryInitialJetEquation ha hb hν hr ξ j hT r

variable [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j true)]

/-- Limiting equations with prescribed covariance multipliers and the ranked heavy load. -/
noncomputable def cirStationaryJetEquationWithMultipliers (M₀ : M[false]) (M₁ : M[true])
    (R : F[true] → G[false] → Y[true]) : CIRPhysicalJetEquation ν rate j T :=
  ⟨cirStationaryInitialLightDiagonalLimit ha hb hν hr ξ j hT M₀,
   cirStationaryInitialHeavyDiagonalLimit ha hb hν hr ξ j hT M₁,
   cirStationaryInitialLightLoad hb hν hr j hT, R⟩

/-- Only the two covariance multipliers and the heavy ranked load vary with the path. -/
theorem cirStationaryJetEquationWithMultipliers_limit (ρ : ℕ → Corr)
    (M₀ : M[false]) (M₁ : M[true]) (R : F[true] → G[false] → Y[true])
    (h₀ : HasStrongTransposeLimit (fun i => cirBochnerBoundedPriceMultiplier hν hr j false hT K[ρ i]) M₀)
    (h₁ : HasStrongTransposeLimit (fun i => cirBochnerBoundedPriceMultiplier hν hr j true hT K[ρ i]) M₁)
    (hR : ∀ g (u : ℕ → G[false]) x, Tendsto u atTop (𝓝 x) →
      Tendsto (fun i => (P[ρ i]).ranked g (u i)) atTop (𝓝 (R g x))) :
    PairedGraphLimit (fun i => P[ρ i])
      (cirStationaryJetEquationWithMultipliers ha hb hν hr ξ j hT M₀ M₁ R) :=
  ⟨hasStrongTransposeLimit_cirStationaryInitialLightDiagonal ha hb hν hr ξ j hT ρ M₀ h₀,
   hasStrongTransposeLimit_cirStationaryInitialHeavyDiagonal ha hb hν hr ξ j hT ρ M₁ h₁,
   fun _ => tendsto_const_nhds, hR⟩

end DufetelleMath.MathematicalFinance
