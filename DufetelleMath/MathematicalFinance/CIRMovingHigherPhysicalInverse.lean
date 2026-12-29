/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingOperatorJets
import DufetelleMath.MathematicalFinance.CIRHigherPhysicalInverseSpace

/-! The nonautonomous two weight inverse on the native weak flux spaces, under scalar bounds on the surface, covariance and drift coefficients. -/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
namespace DufetelleMath.MathematicalFinance
open DufetelleMath.Analysis

attribute [local instance] cirMovingPrincipalFormGraphGroup cirMovingPrincipalFormGraphSpace
set_option backward.isDefEq.respectTransparency false

variable {ν rate a₀ a₁ r B T ξ : ℝ} (hν : 1 < ν) (hr : 0 < rate)
  (s : Icc (0:ℝ) T → CIRMovingSurfaceAt a₀ a₁ r)
  (d : ℤ → Icc (0:ℝ) T → CIRMovingDriftAt B) (hT : 0 ≤ T)
  (hT' : T ≤ cirMovingCommonDuration hν hr a₀ a₁ r B ξ)
local notation "Θ" => Icc (0:ℝ) T
local notation "Idx" => (Θ × ℤ)
local notation "τ" => fun z : Idx => volume.restrict (Ioc 0 z.1.val)
local notation "p[" z "]" => projIcc 0 (z).1.val (z).1.2.1
local notation "j₀" => fun z : Idx => z.2
local notation "d₀" => fun z : Idx => d z.2
local notation "R" => cirMovingPrincipalRadius hν hr a₀ a₁ r
local notation "L" => cirMovingCommonSpeed hν hr a₀ a₁ r B ξ
local notation "i[" z "]" => cirMovingInitialInclusion (z).1
local notation "s₀[" z "]" => s ∘ i[z]
local notation "d₁[" z "]" => d (z).2 ∘ i[z]
local notation "ht[" z "]" => (z).1.2.2.trans hT'

variable [∀ j : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j:ℝ) false)]
  [∀ j : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j:ℝ) true)]
  {n : ℕ}

local notation "U" => BoundedContinuousFunction ℝ ℝ

def HasCIRMovingHigherPhysicalInverse (k : ℕ) : Prop :=
  ∃ P : ∀ t : Θ, ∀ j : ℤ, CIRPhysicalJetEquation ν rate (j:ℝ) t.val,
    IsCIRMovingJetFamily hν hr s d hT' P ∧
    HasCIRHigherPhysicalInverse hν hr T k P

theorem hasCIRMovingHigherPhysicalInverse_of_jetSystem
    (hs : HasCIRMovingJetSystem hν hr s d hT' n) :
    HasCIRMovingHigherPhysicalInverse hν hr s d hT' n := by
  let P := Classical.choose hs
  have hp := Classical.choose_spec hs
  exact ⟨P,hp.1,hasCIRHigherPhysicalInverse_of_system hν hr T n P hp.2⟩

include hT in
theorem cirMoving_higherPhysicalInverse (hξ : 0 < ξ)
    (h : ∀ j, HasCIRMovingPricePath s (d j))
    (hc : ∀ j, HasCIRMovingCovariance s (d j) ν rate ξ)
    (hd : ∀ j k t, CIRMovingRelatedDrifts j k (d j t) (d k t))
    (a D : C(Θ,U)) (ha : ∀ t x, a t x = (s t).a x) (hD : ∀ j t x, D t x = (d j t).D x)
    (hf : HasCIRMovingCoefficientJets (ν := ν) (rate := rate) s d ξ (n+1)) :
    HasCIRMovingHigherPhysicalInverse hν hr s d hT' n := by
  have hbase := exists_cirMovingJetBase hν hr s d hT hT' hξ h hc hd a D ha hD
  exact hasCIRMovingHigherPhysicalInverse_of_jetSystem hν hr s d hT'
    (cirMovingJetSystem_of_coefficientJets hν hr s d hT' hf hbase)

end DufetelleMath.MathematicalFinance
