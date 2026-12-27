/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPerturbedMartingale
import DufetelleMath.MathematicalFinance.CIRPerturbedFactorPositive

/-! The continuous path law of the perturbed adjoint solves the planar
martingale problem and remains in the open half-plane almost surely. -/

open LSV MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false

namespace DufetelleMath.MathematicalFinance

attribute [local instance] cirJointDirectionGroup cirJointDirectionSpace

variable {T ν rate ξ a : ℝ} {k : ℕ} (hT : 0 < T)
    {c : ℝ → ℝ → ℝ} {w p : Icc (0 : ℝ) T × ℝ → ℝ}
local notation "Θ" => Icc (0 : ℝ) T
local notation "State" => (ℝ × ℝ)
local notation "Dir" => (cirJointVarianceDirections T k : Type)
local notation "Param" => (cirFactorDirections T × Dir × Dir)
local notation "Traj" => ContinuousMap (↥Θ) State

/-- All compact smooth tests use the same physical coefficients and path
measure. The event of positivity is independent of the observation date. -/
def IsCIRPerturbedInteriorLaw (ν rate a ξ : ℝ) (c : ℝ → ℝ → ℝ) (w p : Θ × ℝ → ℝ)
    (e : Param) (R : Measure Traj) : Prop :=
  IsProbabilityMeasure R ∧ (∀ᵐ f ∂R, ∀ t, 0 < (f t).2) ∧
  ∃ h : IsCIRPerturbedFieldData c w p, ∀ φ : State → ℝ, IsCIRGeneratorTest φ →
    let M := (cirPerturbedPlanarField hT.le ν rate a ξ e h).pathGeneratorCompensated φ T hT.le
    Martingale M (planarNaturalPathFiltration T) R ∧ ∀ f, Continuous (fun t => M t f)

variable [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate 0 false)]
local notation "V" => (cirClosedEnergyGraph ν rate (cirEnergyMeasure ν rate 0 false) : Type)
local notation "Y" => (V →L[ℝ] (V →L[ℝ] ℝ))

theorem IsCIRPerturbedRealizedPath.interior (hr : 0 < rate) {Q : ℝ → ℝ → ℝ}
    {e : Param} {F : Θ → Y → Prop} {R : Measure Traj}
    {r δ : ℝ} (hball : IsCIRPerturbedCoefficientBall (ξ^2*rate/2) (ν/rate) ξ r δ)
    (he : ‖e‖ ≤ δ) (h : IsCIRPerturbedFieldData c w p)
    (hl : IsCIRPerturbedRealizedPath (ν := ν) (rate := rate) hT ξ a Q c w p e F R) :
    IsCIRPerturbedInteriorLaw hT ν rate a ξ c w p e R := by
  have ht := IsCIRPerturbedRealizedPath.factorPositive R hr hball he h.1 h.2.1 h.2.2 hl
  obtain ⟨_,_,_,_,_,_,hR,_,_,_,_,hg⟩ := hl
  exact ⟨hR,ht,h,fun _ hf => HasCIRPerturbedHistoryGenerator.martingale hT.le R hg h hf⟩

end DufetelleMath.MathematicalFinance
