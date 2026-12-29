/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingPureScalarFibre
import DufetelleMath.MathematicalFinance.CIRPhysicalPivotSource

/-! State-independent price sources with the moving factor vector in the two physical pivots. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

local instance : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩

variable {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate)

local notation "γ[" w "]" =>
  (gammaMeasure ν rate).withDensity (fun y => ENNReal.ofReal (if w then 1+y else 1))
local notation "H[" w "]" => (Lp ℝ 2 γ[w] : Type)
local notation "ω[" j "]" => volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight j)
local notation "μ[" j "," w "]" => cirEnergyMeasure ν rate j w
local notation "F[" j "," w "]" => (Lp H[w] 2 ω[j] : Type)
local notation "P[" j "," w "]" => (Lp ℝ 2 μ[j,w] : Type)
local notation "S[" j "," w "]" => cirProductPivotSections hν hr j w
local notation "R" => cirFactorFibreRestrictHeavy ν rate

variable {T : ℝ} (hT : 0 ≤ T)
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "Y[" b "]" => (∀ i : ℤ, ℕ → Lp P[(i : ℝ),b] 2 τ)
variable (α : C(Icc (0:ℝ) T,ℝ)) (hα : ∀ t, α t ≤ rate/4)
local notation "G[" b "]" => cirMovingRootFibrePath hν hr α hα b
local notation "π₀" => projIcc 0 T hT
local notation "U[" s "," z "]" => cirScalarBochnerJet hT s z
local notation "N[" k "," z "]" => cirScalarTimeJetNorm (s := k) hT z

/-- Moving square-root factor times a first-order scalar source. -/
def IsCIRMovingPurePivotSource (heavy : Bool) (s : ℕ) (z : cirScalarBochnerJetDomain hT s)
    (b c : ℕ → ℝ → ℝ → ℝ) (u : Y[heavy]) : Prop :=
  ∀ i : ℤ, ∀ᵐ t ∂τ, ∀ᵐ x ∂volume,
    S[(i : ℝ),heavy] (u i 0 t) x =
      (b 0 t x * U[s,z] i 1 t x + c 0 t x * U[s,z] i 0 t x) • G[heavy] (π₀ t)

def IsCIRMovingPureFibreSource (heavy : Bool) (s : ℕ) (z : cirScalarBochnerJetDomain hT s)
    (b c : ℕ → ℝ → ℝ → ℝ) (u : ∀ i : ℤ, ℕ → Lp F[(i : ℝ),heavy] 2 τ) : Prop :=
    ∀ i : ℤ, ∀ᵐ t ∂τ, ∀ᵐ x ∂volume, u i 0 t x =
      b 0 t x • cirMovingFibreJet hT G[heavy] U[s,z] i 1 t x +
      c 0 t x • cirMovingFibreJet hT G[heavy] U[s,z] i 0 t x

private theorem movingPureSource_value (heavy : Bool) (s : ℕ) (z : cirScalarBochnerJetDomain hT s)
    {b c : ℕ → ℝ → ℝ → ℝ} (u : ∀ i : ℤ, ℕ → Lp F[(i : ℝ),heavy] 2 τ)
    (hu : IsCIRMovingPureFibreSource hν hr hT α hα heavy s z b c u) :
    IsCIRMovingPurePivotSource hν hr hT α hα heavy s z b c (cirFibrePivotJet hν hr heavy u) := by
  intro i
  filter_upwards [hu i,cirFibrePivotTimeInverse_section_ae hν hr (i : ℝ) heavy (u i 0),
    cirMovingFibreJet_ae hT G[heavy] U[s,z] i 1,cirMovingFibreJet_ae hT G[heavy] U[s,z] i 0] with t ht he hd hz
  filter_upwards [ht,hd,hz] with x hx hx₁ hx₀
  refine (congrArg (fun p : F[(i : ℝ),heavy] => p x) he).trans (hx.trans ?_)
  rw [hx₁,hx₀,add_smul,mul_smul,mul_smul]

variable [∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) false)]
    [∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) true)]

def HasCIRMovingPurePivotSource (n : ℕ) (z : cirScalarBochnerJetDomain hT (n+1))
    (b c : ℕ → ℝ → ℝ → ℝ) (D A K : ℝ) : Prop :=
    ∃ (u : Y[false]) (u' : Y[true]), IsCIRTwoWeightPivotJet u u' n
        (cirFirstOrderFibreBudget (n+1) D A (‖G[false]‖ * K))
        (cirFirstOrderFibreBudget n D A (‖G[true]‖ * K)) ∧
      IsCIRMovingPurePivotSource hν hr hT α hα false (n+1) z b c u ∧
      IsCIRMovingPurePivotSource hν hr hT α hα true (n+1) z b c u'

def HasCIRMovingScalarTimeBound (s : ℕ) (z : cirScalarBochnerJetDomain hT s) (K : ℝ) : Prop :=
  ∀ i k, k ≤ s+1 → ‖cirScalarBochnerJet hT s z i k‖ ≤ K

/-- Use only the square-time bound on the scalar jet. This permits a separate
small-time estimate without changing the trace part of the scalar norm. -/
theorem exists_cirMovingPurePivotSource_of_bound (n : ℕ) (z : cirScalarBochnerJetDomain hT (n+1))
    {b c : ℕ → ℝ → ℝ → ℝ} {D A K : ℝ}
    (hz : HasCIRMovingScalarTimeBound hT (n+1) z K)
    (hb : IsCIRBoundedPriceJet τ b (n+1) D) (hc : IsCIRBoundedPriceJet τ c (n+1) A) :
    HasCIRMovingPurePivotSource hν hr hT α hα n z b c D A K := by
  let _ : IsFiniteMeasure (γ[false]) := cirFactorEnergyMeasure_finite hν hr false
  let _ : IsFiniteMeasure (γ[true]) := cirFactorEnergyMeasure_finite hν hr true
  have H : IsCIRFibreJetPair (cirFactorFibreRestrictHeavy ν rate)
      (cirMovingFibreJet hT G[false] U[n+1,z]) (cirMovingFibreJet hT G[true] U[n+1,z])
      (n+1) (‖G[false]‖ * K) (‖G[true]‖ * K) :=
    ⟨isCIRFibreJet_moving hT G[false] hz (cirScalarBochnerJet_ae hT (n+1) z)
      (cirScalarBochnerJet_weakTest hT (n+1) z),
    (isCIRFibreJet_moving hT G[true] hz (cirScalarBochnerJet_ae hT (n+1) z)
      (cirScalarBochnerJet_weakTest hT (n+1) z)).truncate (Nat.le_succ (n+1)),
    IsCIRFibreJetPair.agree (isCIRFibreJetPair_movingScalar hT (n+1) z hν hr α hα)⟩
  obtain ⟨u,u',hu,eu,eu'⟩ := H.exists_firstOrder hb hc
  exact ⟨_,_,isCIRTwoWeightPivotJet_of_pair hν hr hu,
    movingPureSource_value hν hr hT α hα false (n+1) z u eu,movingPureSource_value hν hr hT α hα true (n+1) z u' eu'⟩

/-- This source does not require the constant state to belong to the time
energy graph. Its budget uses only the gamma moments and the scalar norm. -/
theorem exists_cirMovingPurePivotSource (n : ℕ) (z : cirScalarBochnerJetDomain hT (n+1))
    {b c : ℕ → ℝ → ℝ → ℝ} {D A : ℝ}
    (hb : IsCIRBoundedPriceJet τ b (n+1) D) (hc : IsCIRBoundedPriceJet τ c (n+1) A) :
    HasCIRMovingPurePivotSource hν hr hT α hα n z b c D A N[n+1,z] :=
  exists_cirMovingPurePivotSource_of_bound hν hr hT α hα n z
    (norm_cirScalarBochnerJet_le hT (n+1) z) hb hc

end DufetelleMath.MathematicalFinance
