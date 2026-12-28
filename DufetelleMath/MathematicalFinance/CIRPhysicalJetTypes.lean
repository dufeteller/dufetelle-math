/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRCompensatedGaussianOrderZeroSolutions
import DufetelleMath.MathematicalFinance.CIRUniformRankedHeavyPhysicalPriceJet

/-! Common graph types and physical operators for simultaneous price-jet estimates. -/

open MeasureTheory Set
open scoped ENNReal ContDiff

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 240000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

attribute [local instance] cirUniformRankedHeavyGraphGroup cirUniformRankedHeavyGraphSpace

/-- Time measure on an initial interval. -/
noncomputable abbrev cirPhysicalJetTime (T : ℝ) := volume.restrict (Ioc 0 T)

/-- Bounded space-time coefficient on a price band. -/
abbrev cirPhysicalJetCoefficient (ν rate j T : ℝ) (w : Bool) : Type :=
  ↥(Lp ↥(Lp ℝ ⊤ (cirEnergyMeasure ν rate j w)) ⊤ (cirPhysicalJetTime T))

/-- Weighted pivot for one price band. -/
abbrev cirPhysicalJetPivot (ν rate j : ℝ) (w : Bool) : Type :=
  ↥(Lp ℝ 2 (cirEnergyMeasure ν rate j w))

/-- Closed spatial energy graph. -/
abbrev cirPhysicalJetGraph (ν rate j : ℝ) (w : Bool)
    [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j w)] : Type :=
  ↥(cirClosedEnergyGraph ν rate (cirEnergyMeasure ν rate j w))

/-- Two normalized Bochner flux components. -/
abbrev cirPhysicalJetSource (ν rate j T : ℝ) (w : Bool) : Type :=
  ↥(Lp (cirPhysicalJetPivot ν rate j w × cirPhysicalJetPivot ν rate j w) 2 (cirPhysicalJetTime T))

/-- Pivot pairing for the evolution graph. -/
noncomputable abbrev cirPhysicalJetMass (ν rate j : ℝ) (w : Bool)
    [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j w)] :=
  hilbertPivotMass (cirClosedEnergyGraph_component ν rate (cirEnergyMeasure ν rate j w) 0)

/-- Time graph with zero initial trace. -/
noncomputable abbrev cirPhysicalJetTimeGraph (ν rate j T : ℝ) (w : Bool)
    [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j w)] : Type :=
  ↥(zeroTraceTimeGraph (μ := cirPhysicalJetTime T) (cirPhysicalJetMass ν rate j w) 0)

/-- Space of time-dependent energy duals. -/
abbrev cirPhysicalJetDual (ν rate j T : ℝ) (w : Bool)
    [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j w)] : Type :=
  ↥(Lp (cirPhysicalJetGraph ν rate j w →L[ℝ] ℝ) 2 (cirPhysicalJetTime T))

/-- Full light forward operator. -/
noncomputable abbrev cirPhysicalJetLightEvolution {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (ξ j : ℝ)
    [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]
    (a D c L q : cirPhysicalJetCoefficient ν rate j T false) :
    cirPhysicalJetTimeGraph ν rate j T false →L[ℝ] cirPhysicalJetDual ν rate j T false :=
  cirFullLightEvolution hν hr ξ j a D c L q

/-- Heavy forward operator without the projected load. -/
noncomputable abbrev cirPhysicalJetHeavyEvolution {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (ξ j : ℝ)
    [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j true)]
    (a D c L σ q : cirPhysicalJetCoefficient ν rate j T true) :
    cirPhysicalJetTimeGraph ν rate j T true →L[ℝ] cirPhysicalJetDual ν rate j T true :=
  zeroTraceEvolutionOfClass (cirPhysicalJetMass ν rate j true)
    (cirBochnerTranslatedSpatialForm hν hr ξ j true false a D c L σ q 0)

/-- Price translation of a zero-trace state. -/
noncomputable abbrev cirPhysicalJetOrbit {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate)
    (j : ℝ) (w : Bool) [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j w)]
    (g : cirPhysicalJetTimeGraph ν rate j T w) : ℝ → cirPhysicalJetTimeGraph ν rate j T w :=
  fun d => cirZeroTracePriceShift hν hr j w d g

/-- Price translation of a normalized flux pair. -/
noncomputable abbrev cirPhysicalJetSourceOrbit {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate)
    (j : ℝ) (w : Bool) (f : cirPhysicalJetSource ν rate j T w) : ℝ → cirPhysicalJetSource ν rate j T w :=
  fun d => cirBochnerPriceShiftFluxPair hν hr j w d f

/-- Light divergence load. -/
noncomputable abbrev cirPhysicalJetLightLoad {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate)
    (j : ℝ) [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]
    (L : cirPhysicalJetCoefficient ν rate j T false) (f : cirPhysicalJetSource ν rate j T false) :
    cirPhysicalJetDual ν rate j T false :=
  cirBochnerTranslatedFluxLoad hν hr j false L 0 f 0

/-- Heavy divergence load including the projection of the light state. -/
noncomputable abbrev cirPhysicalJetHeavyLoad {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate)
    (j : ℝ) [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]
    [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j true)]
    (a D c L σ : cirPhysicalJetCoefficient ν rate j T true) (f : cirPhysicalJetSource ν rate j T true)
    (g : cirPhysicalJetTimeGraph ν rate j T false) : cirPhysicalJetDual ν rate j T true :=
  cirBochnerTranslatedFluxLoad hν hr j true L σ f 0 + cirFullHeavyProjectedBochnerLoad hν hr j a D c L σ g.val.1

variable {a b ν rate T : ℝ} (ha : 0 < a) (hb : 1 ≤ b) (hν : 1 < ν) (hr : 0 < rate)
  (ξ j : ℝ) (hT : 0 ≤ T)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j true)]

local notation "μ[" w "]" => cirEnergyMeasure ν rate j w
local notation "F[" w "]" => cirPhysicalJetSource ν rate j T w
local notation "G[" w "]" => cirPhysicalJetTimeGraph ν rate j T w
local notation "Y[" w "]" => cirPhysicalJetDual ν rate j T w
local notation "A" => ContinuousMap.const (Icc (0 : ℝ) T) (BoundedContinuousFunction.const ℝ a)
local notation "D" => cirGaussianCompensatedDriftPath (T := T) ha.le hb
local notation "C" => cirBoundedStationaryCovariancePath (ν := ν) (rate := rate) a ξ
  (cirGaussianCompensatedCorrelationPath (T := T) ha.le hb ν ξ (ν/rate))
local notation "L" => cirGaussianCompensatedOperatorPriceScorePath (T := T) ha.le hb j
local notation "Q" => cirGaussianCompensatedReactionPath (T := T) ha.le hb
local notation "σ" => cirStationaryVerticalBochnerTestScore hν (rate := rate) j true hT
local notation "light[" p "]" => cirLightBochnerPriceCoefficient hν hr j hT (cirBoundedPriceCoefficientPath j p)
local notation "heavy[" p "]" => cirBochnerPriceCoefficientWeight hν hr j true hT (cirBoundedPriceCoefficientPath j p)

/-- Complete light diagonal at the compensated reference. -/
noncomputable abbrev cirCompensatedLightDiagonal : G[false] →L[ℝ] Y[false] :=
  cirPhysicalJetLightEvolution hν hr ξ j light[A] light[D] light[C] light[L] light[Q]

/-- Local heavy diagonal, with the stationary vertical test correction. -/
noncomputable abbrev cirCompensatedHeavyDiagonal : G[true] →L[ℝ] Y[true] :=
  cirPhysicalJetHeavyEvolution hν hr ξ j heavy[A] heavy[D] heavy[C] heavy[L] σ heavy[Q]

/-- Raw light source in the compensated equation. -/
noncomputable abbrev cirCompensatedLightLoad (f : F[false]) : Y[false] :=
  cirPhysicalJetLightLoad hν hr j light[L] f

/-- Raw heavy source plus the rank term generated by the full light state. -/
noncomputable abbrev cirCompensatedHeavyLoad (f : F[true]) (u : G[false]) : Y[true] :=
  cirPhysicalJetHeavyLoad hν hr j heavy[A] heavy[D] heavy[C] heavy[L] σ f u

/-- The order-zero pair used in every derivative estimate. -/
noncomputable abbrev cirCompensatedBandSolve
    (e₀ : G[false] ≃L[ℝ] Y[false]) (e₁ : G[true] ≃L[ℝ] Y[true]) :
    F[true] →L[ℝ] G[false] × G[true] :=
  cirPhysicalPairedSolveMap hν hr j light[L] heavy[A] heavy[D] heavy[C] heavy[L] σ e₀ e₁

omit [IsLocallyFiniteMeasure μ[false]] [IsLocallyFiniteMeasure μ[true]] in
include hν hr in
/-- Comparison of the two stationary factor weights with the same price window. -/
theorem cirPhysicalJet_light_le_heavy : μ[false] ≤ (1 : ℝ≥0∞) • μ[true] := by
  rw [cirLightEnergyMeasure_eq_prod,one_smul]
  exact cirLightMeasure_le hν hr j true

/-- Equality of the underlying energy states after changing the factor weight. -/
def cirPhysicalJetMatches (u : G[false]) (v : G[true]) : Prop :=
  (cirClosedEnergyGraph_restrictMeasure ν rate ENNReal.one_ne_top
    (cirPhysicalJet_light_le_heavy hν hr j)).compLpL 2 (cirPhysicalJetTime T) v.val.1 = u.val.1

end DufetelleMath.MathematicalFinance
