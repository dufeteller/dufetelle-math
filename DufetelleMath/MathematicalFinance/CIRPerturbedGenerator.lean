/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPerturbedSpaceTimeCoefficients
import DufetelleMath.MathematicalFinance.CIRPerturbedDirectionRead
import DufetelleMath.MathematicalFinance.CIRMarkedProjection

/-! Generator integrability for the physical law of one analytic realization. -/

open MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (hT : 0 < T)
  [ι₀ : ∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) false)]
  [ι₁ : ∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) true)]

local notation "Z[" n "]" => cirScalarBochnerJetDomain hT.le (n+1)
local notation "X[" n "]" => @cirPairedEnergyJet ν rate T hν hr hT.le ι₀ ι₁ n
local notation "Θ" => Icc (0 : ℝ) T

local notation "Eval[" hs "," z "]" => fun t : Θ × ℝ => scalarPriceRepresentative hT.le hs z t.1 t.2
local notation "Law[" n "," p "," x "]" => cirPhysicalStateLaw hν hr hT n p x

attribute [local instance] cirJointDirectionGroup cirJointDirectionSpace

local notation "Dir[" n "]" => (cirJointVarianceDirections T (n+1) : Type)
local notation "C[" n "]" => (cirFactorDirections T × Dir[n] × Dir[n])

/-- Global multiplier property of the physical scalar representative. -/
def IsCIRBoundedScalarJet {s : ℕ} (hs : 2 ≤ s)
    (w : cirScalarBochnerJetDomain hT.le s) : Prop :=
  IsCIRBoundedMultiplier (Eval[hs,w])

/-- The continuous representative of a scalar jet is globally bounded,
including the time endpoints. -/
theorem isCIRBoundedMultiplier_scalarJet {s : ℕ} (hs : 2 ≤ s)
    (w : cirScalarBochnerJetDomain hT.le s) :
    IsCIRBoundedScalarJet hT hs w := by
  let C := (2 * (Real.sqrt (Real.exp (-Real.sqrt 2)))⁻¹) * cirScalarTimeJetNorm (s := s) hT.le w
  exact ⟨(continuous_scalarPriceRepresentative hT.le hs w).measurable,
    max 0 C,le_max_left _ _,fun z =>
      (scalarPriceRepresentative_value_deriv_le hT.le hs w z.1 z.2).1.trans (le_max_right _ _)⟩

theorem isCIRBoundedMultiplier_jointDirection {s : ℕ} (e : cirJointVarianceDirections T s) :
    IsCIRBoundedMultiplier (fun z : Θ × ℝ × ℝ => cirJointVarianceValue e z.1 z.2) :=
  ⟨cirJointVarianceValue_jointlyMeasurable e,‖e‖,norm_nonneg _,fun z =>
    cirJointVarianceValue_bound e z.1 z.2⟩

theorem isCIRBoundedMultiplier_factorDirectionB (p : cirFactorDirections T) :
    IsCIRBoundedMultiplier (fun z : Θ × ℝ => cirFactorDirectionB p z.1 z.2) :=
  ⟨cirFactorDirectionB_jointlyMeasurable p,‖p‖,norm_nonneg _,fun z =>
    cirFactorDirectionB_bound p z.1 z.2⟩

theorem isCIRBoundedMultiplier_factorDirectionE (p : cirFactorDirections T) :
    IsCIRBoundedMultiplier (fun z : Θ × ℝ => cirFactorDirectionE p z.1 z.2) :=
  ⟨cirFactorDirectionE_jointlyMeasurable p,‖p‖,norm_nonneg _,fun z =>
    cirFactorDirectionE_bound p z.1 z.2⟩

/-- All five coefficients are integrated against the physical state law
with the same scalar corrections and the same three perturbation jets. -/
def HasCIRPerturbedGenerator (n : ℕ) (hs : 2 ≤ n+1) (a ξ : ℝ)
    (c p : ℝ → ℝ → ℝ) (u : C[n]) (x : X[n]) (w y : Z[n]) : Prop :=
  HasCIRPerturbedCoefficients ν rate a ξ c Eval[hs,w] Eval[hs,y]
    (cirFactorDirectionB u.1) (cirFactorDirectionE u.1)
    (cirJointVarianceValue u.2.1) (cirJointVarianceValue u.2.2) Law[n,p,x]

theorem hasCIRPerturbedGenerator (n : ℕ) (hs : 2 ≤ n+1) (a ξ : ℝ)
    (c p : ℝ → ℝ → ℝ) (u : C[n]) (x : X[n]) (w y : Z[n])
    (hc : Measurable (fun s : ℝ × ℝ => c s.1 s.2) ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ t x, |c t x| ≤ C)
    (hρ : HasCIRSpaceTimeLaw (Law[n,p,x])) :
    HasCIRPerturbedGenerator hν hr hT n hs a ξ c p u x w y := by
  obtain ⟨mc,M,hM,hc⟩ := hc
  have hw := isCIRBoundedMultiplier_scalarJet hT hs w
  have hy := isCIRBoundedMultiplier_scalarJet hT hs y
  have hv := isCIRBoundedMultiplier_jointDirection u.2.1
  have hd := isCIRBoundedMultiplier_jointDirection u.2.2
  unfold HasCIRPerturbedGenerator
  refine @HasCIRSpaceTimeLaw.perturbedCoefficients T ν rate a ξ c Eval[hs,w] Eval[hs,y]
    (cirFactorDirectionB u.1) (cirFactorDirectionE u.1)
    (cirJointVarianceValue u.2.1) (cirJointVarianceValue u.2.2)
    (Law[n,p,x]) hρ ⟨mc,M,hM,fun z => hc z.1 z.2⟩ hw hy
    (isCIRBoundedMultiplier_factorDirectionB u.1) (isCIRBoundedMultiplier_factorDirectionE u.1) hv hd

end DufetelleMath.MathematicalFinance
