/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPhysicalJetEquation
import DufetelleMath.MathematicalFinance.CIRStationaryInitialPriceUniformPairedBudget

/-! Order-zero diagonal inverses on all initial intervals at the stationary initial law. -/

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

section Operators

variable {a b ν rate T : ℝ} (ha : 0 < a) (hb : 1 ≤ b) (hν : 1 < ν) (hr : 0 < rate)
  (ξ j : ℝ) (hT : 0 ≤ T)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j true)]
  (ρ : C(Icc (0 : ℝ) T,BoundedContinuousFunction ℝ ℝ))

local notation "F[" w "]" => cirPhysicalJetSource ν rate j T w
local notation "G[" w "]" => cirPhysicalJetTimeGraph ν rate j T w
local notation "Y[" w "]" => cirPhysicalJetDual ν rate j T w
local notation "A" => ContinuousMap.const (Icc (0 : ℝ) T) (BoundedContinuousFunction.const ℝ a)
local notation "D" => cirStationaryBoundedPriceDriftPath (T := T) ha.le (zero_le_one.trans hb)
local notation "C" => cirBoundedStationaryCovariancePath (ν := ν) (rate := rate) a ξ ρ
local notation "L" => cirStationaryOperatorPriceScorePath (T := T) (zero_le_one.trans hb) j
local notation "Q" => (0 : C(Icc (0 : ℝ) T,BoundedContinuousFunction ℝ ℝ))
local notation "σ" => cirStationaryVerticalBochnerTestScore hν (rate := rate) j true hT
local notation "light[" p "]" => cirLightBochnerPriceCoefficient hν hr j hT (cirBoundedPriceCoefficientPath j p)
local notation "heavy[" p "]" => cirBochnerPriceCoefficientWeight hν hr j true hT (cirBoundedPriceCoefficientPath j p)

/-- Full light diagonal for a fixed stationary correlation path. -/
noncomputable abbrev cirStationaryInitialLightDiagonal : G[false] →L[ℝ] Y[false] :=
  cirPhysicalJetLightEvolution hν hr ξ j light[A] light[D] light[C] light[L] light[Q]

/-- Local heavy diagonal, including the stationary vertical test correction. -/
noncomputable abbrev cirStationaryInitialHeavyDiagonal : G[true] →L[ℝ] Y[true] :=
  cirPhysicalJetHeavyEvolution hν hr ξ j heavy[A] heavy[D] heavy[C] heavy[L] σ heavy[Q]

/-- The light source depends on the price score alone. -/
noncomputable abbrev cirStationaryInitialLightLoad (f : F[false]) : Y[false] :=
  cirPhysicalJetLightLoad hν hr j light[L] f

/-- Raw heavy source plus the projected rank-one contribution from the light state. -/
noncomputable abbrev cirStationaryInitialHeavyLoad (f : F[true]) (u : G[false]) : Y[true] :=
  cirPhysicalJetHeavyLoad hν hr j heavy[A] heavy[D] heavy[C] heavy[L] σ f u

/-- The stationary order-zero solution pair at a single center and duration. -/
noncomputable abbrev cirStationaryInitialBandSolve
    (e₀ : G[false] ≃L[ℝ] Y[false]) (e₁ : G[true] ≃L[ℝ] Y[true]) :
    F[true] →L[ℝ] G[false] × G[true] :=
  cirPhysicalPairedSolveMap hν hr j light[L] heavy[A] heavy[D] heavy[C] heavy[L] σ e₀ e₁

/-- The two physical equations for a stationary initial law and a fixed correlation. -/
noncomputable def cirStationaryInitialJetEquation : CIRPhysicalJetEquation ν rate j T :=
  ⟨cirStationaryInitialLightDiagonal ha hb hν hr ξ j hT ρ,
    cirStationaryInitialHeavyDiagonal ha hb hν hr ξ j hT ρ,
    cirStationaryInitialLightLoad hb hν hr j hT,
    cirStationaryInitialHeavyLoad ha hb hν hr ξ j hT ρ⟩

end Operators

variable {a b ν rate ξ r R₀ : ℝ} (ha : 0 < a) (hb : 1 ≤ b) (hν : 1 < ν) (hr : 0 < rate)
  (hξ : 0 < ξ) (hr₀ : 0 ≤ r) (hr₁ : r < 1) (hR₀ : 0 ≤ R₀)

/-- This cap depends on the order-one correlation budget, independently of time and jet order. -/
noncomputable def cirStationaryInitialHigherPhysicalInverseCap (hb : 1 ≤ b) (hν : 1 < ν)
    (hr : 0 < rate) (hξ : 0 < ξ) (hr₀ : 0 ≤ r) (hr₁ : r < 1) (hR₀ : 0 ≤ R₀) : ℝ :=
  (exists_cirStationaryInitialPriceUniformPairedBudget hb hν hr hξ hr₀ hr₁ hR₀).choose

theorem cirStationaryInitialHigherPhysicalInverseCap_pos :
    0 < cirStationaryInitialHigherPhysicalInverseCap hb hν hr hξ hr₀ hr₁ hR₀ :=
  (exists_cirStationaryInitialPriceUniformPairedBudget hb hν hr hξ hr₀ hr₁ hR₀).choose_spec.1

local notation "G[" j "," T "," w "]" => cirPhysicalJetTimeGraph ν rate j T w
local notation "Y[" j "," T "," w "]" => cirPhysicalJetDual ν rate j T w
local notation "F[" j "," T "]" => cirPhysicalJetSource ν rate j T true

/-- The same inverse budgets and the same weight comparison hold at every admissible
duration, price center and correlation. -/
theorem exists_cirStationaryInitialBandEquivalences (T₀ : ℝ)
    (ha₀ : a ≤ cirStationaryInitialHigherPhysicalInverseCap hb hν hr hξ hr₀ hr₁ hR₀) :
    ∃ U B₀ B₁ : ℝ, 0 ≤ U ∧ 0 ≤ B₀ ∧ 0 ≤ B₁ ∧ ∀ {T : ℝ} (j : ℝ) (hT : 0 ≤ T) (_ : T ≤ T₀)
      [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]
      [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j true)]
      (ρ : C(Icc (0 : ℝ) T,BoundedContinuousFunction ℝ ℝ))
      (_ : ∀ t, ContDiff ℝ 1 (ρ t)) (_ : ∀ t x, |ρ t x| ≤ r)
      (_ : ∀ t x, |ρ t x| + |deriv (ρ t) x| ≤ R₀),
      ∃ (e₀ : G[j,T,false] ≃L[ℝ] Y[j,T,false]) (e₁ : G[j,T,true] ≃L[ℝ] Y[j,T,true]),
        e₀.toContinuousLinearMap = cirStationaryInitialLightDiagonal ha hb hν hr ξ j hT ρ ∧
        e₁.toContinuousLinearMap = cirStationaryInitialHeavyDiagonal ha hb hν hr ξ j hT ρ ∧
        ‖e₀.symm.toContinuousLinearMap‖ ≤ B₀ ∧ ‖e₁.symm.toContinuousLinearMap‖ ≤ B₁ ∧
        let S := cirStationaryInitialBandSolve ha hb hν hr ξ j hT ρ e₀ e₁
        ‖S‖ ≤ U ∧ ∀ f : F[j,T], cirPhysicalJetMatches hν hr j (S f).1 (S f).2 := by
  have H := @(exists_cirStationaryInitialPriceUniformPairedBudget hb hν hr hξ hr₀ hr₁ hR₀).choose_spec.2
    a T₀ ha ha₀
  have h := H.choose_spec.choose_spec.choose_spec
  refine ⟨H.choose,H.choose_spec.choose,H.choose_spec.choose_spec.choose,h.1,h.2.1,h.2.2.1,?_⟩
  intro T j hT hTop hLight hHeavy ρ hρ hρb hρd
  have step := @h.2.2.2 T j hT hTop hLight
    (fun w => cirEnergyMeasure_locallyFinite (zero_lt_one.trans hν) hr j w) ρ hρ hρb hρd
  refine step.elim fun e₀ h' => h'.elim fun e₁ he => ?_
  refine ⟨e₀,e₁,?_,?_,he.2.2.1,he.2.2.2.1,?_,?_⟩
  · exact he.1
  · exact he.2.1
  · exact he.2.2.2.2.1
  · exact he.2.2.2.2.2

end DufetelleMath.MathematicalFinance
