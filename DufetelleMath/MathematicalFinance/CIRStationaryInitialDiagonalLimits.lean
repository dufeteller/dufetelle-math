/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIREvolutionCovarianceLimit
import DufetelleMath.MathematicalFinance.CIRStationaryInitialFixedScore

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

variable {a b ν rate T : ℝ} (ha : 0 < a) (hb : 1 ≤ b) (hν : 1 < ν) (hr : 0 < rate) (ξ j : ℝ) (hT : 0 ≤ T)

local notation "μ[" w "]" => cirEnergyMeasure ν rate j w
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "H[" w "]" => cirPhysicalJetPivot ν rate j w
local notation "G[" w "]" => cirPhysicalJetTimeGraph ν rate j T w
local notation "Y[" w "]" => cirPhysicalJetDual ν rate j T w
local notation "M[" w "]" => ((Lp H[w] 2 τ : Type) →L[ℝ] (Lp H[w] 2 τ : Type))
local notation "m[" w "]" => lpTopMultiplier μ[w] 2
local notation "Corr" => C(Icc (0 : ℝ) T, BoundedContinuousFunction ℝ ℝ)
local notation "A" => ContinuousMap.const (Icc (0 : ℝ) T) (BoundedContinuousFunction.const ℝ a)
local notation "D" => cirStationaryBoundedPriceDriftPath (T := T) ha.le (zero_le_one.trans hb)
local notation "K[" r "]" => cirBoundedStationaryCovariancePath (ν := ν) (rate := rate) a ξ r
local notation "L" => cirStationaryOperatorPriceScorePath (T := T) (zero_le_one.trans hb) j
local notation "Q" => (0 : C(Icc (0 : ℝ) T,BoundedContinuousFunction ℝ ℝ))
local notation "σ" => cirStationaryVerticalBochnerTestScore hν (rate := rate) j true hT
local notation "light[" p "]" => cirLightBochnerPriceCoefficient hν hr j hT (cirBoundedPriceCoefficientPath j p)
local notation "heavy[" p "]" => cirBochnerPriceCoefficientWeight hν hr j true hT (cirBoundedPriceCoefficientPath j p)
local notation "l[" w "]" => cirStationaryOperatorScoreClass hb hν hr j w hT

section HeavyWeight

variable [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j true)]

/-- Stationary heavy diagonal at the strong covariance multiplier limit. -/
noncomputable def cirStationaryInitialHeavyDiagonalLimit (M : M[true]) : G[true] →L[ℝ] Y[true] :=
  cirHeavyEvolutionWithMultiplier hν hr ξ j heavy[A] heavy[D] heavy[L] σ heavy[Q] l[true] M

theorem hasStrongTransposeLimit_cirStationaryInitialHeavyDiagonal
    (ρ : ℕ → Corr) (M : M[true])
    (hM : HasStrongTransposeLimit (fun i => cirBochnerBoundedPriceMultiplier hν hr j true hT K[ρ i]) M) :
    HasStrongTransposeLimit (fun i => cirStationaryInitialHeavyDiagonal ha hb hν hr ξ j hT (ρ i))
      (cirStationaryInitialHeavyDiagonalLimit ha hb hν hr ξ j hT M) :=
  hasStrongTransposeLimit_cirPhysicalJetHeavyEvolution hν hr ξ j heavy[A] heavy[D] heavy[L] σ heavy[Q] l[true]
    (cirStationaryOperatorScoreClass_ae hb hν hr j true hT) (fun i => heavy[K[ρ i]]) M hM

end HeavyWeight

theorem cirBochnerBoundedPriceMultiplier_light (p : Corr) :
    cirBochnerBoundedPriceMultiplier hν hr j false hT p =
      bochnerBilinearMixed (p := 2) (m[false]) light[p] := by
  unfold cirBochnerBoundedPriceMultiplier
  rw [cirBochnerPriceCoefficientWeight_light hν hr j hT]

section LightWeight

variable [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]

/-- Stationary full light diagonal at the strong covariance multiplier limit. -/
noncomputable def cirStationaryInitialLightDiagonalLimit (M : M[false]) : G[false] →L[ℝ] Y[false] :=
  cirFullLightEvolutionWithMultiplier hν hr ξ j light[A] light[D] light[L] light[Q] l[false] M

theorem hasStrongTransposeLimit_cirStationaryInitialLightDiagonal
    (ρ : ℕ → Corr) (M : M[false])
    (hM : HasStrongTransposeLimit (fun i => cirBochnerBoundedPriceMultiplier hν hr j false hT K[ρ i]) M) :
    HasStrongTransposeLimit (fun i => cirStationaryInitialLightDiagonal ha hb hν hr ξ j hT (ρ i))
      (cirStationaryInitialLightDiagonalLimit ha hb hν hr ξ j hT M) := by
  have hEq : (fun i => cirBochnerBoundedPriceMultiplier hν hr j false hT K[ρ i]) =
      (fun i => bochnerBilinearMixed (p := 2) (m[false]) light[K[ρ i]]) :=
    funext fun i => cirBochnerBoundedPriceMultiplier_light hν hr j hT K[ρ i]
  rw [hEq] at hM
  exact hasStrongTransposeLimit_cirPhysicalJetLightEvolution hν hr ξ j light[A] light[D] light[L]
    light[Q] l[false] (cirStationaryOperatorScoreClass_light_ae hb hν hr j hT)
    (fun i => light[K[ρ i]]) M hM

end LightWeight

end DufetelleMath.MathematicalFinance
