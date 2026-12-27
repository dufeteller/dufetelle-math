/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRTwoWeightPivotSource
import DufetelleMath.MathematicalFinance.CIRPhysicalFibreProduct

/-! First-order normalized source for a physical state and a uniform scalar field. -/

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

variable {τ : Measure ℝ}
variable (heavy : Bool) {n : ℕ} {B : ℝ}
local notation "L[" j "," w "]" => cirFibrePivotTimeInverse (τ := τ) hν hr (j : ℝ) w
local notation "X[" b "]" => (∀ i : ℤ, ℕ → Lp F[(i : ℝ),b] 2 τ)
local notation "Y[" b "]" => (∀ i : ℤ, ℕ → Lp P[(i : ℝ),b] 2 τ)

local notation "Z" => (∀ i : ℤ, ℕ → Lp (Lp ℝ 2 ω[(i : ℝ)]) 2 τ)

/-- Both pivot coordinates of the same normalized source before pairing the
price and covariance channels. -/
def HasCIRTwoWeightPivotSource (z : Z) (v : X[false]) (v' : X[true]) (n : ℕ)
    (b c : ℕ → ℝ → ℝ → ℝ) (B₀ B₁ : ℝ) : Prop :=
  ∃ (u : Y[false]) (u' : Y[true]), IsCIRTwoWeightPivotJet u u' n B₀ B₁ ∧
    IsCIRPivotSource hν hr false z v b c u ∧ IsCIRPivotSource hν hr true z v' b c u'

variable {T : ℝ} (hT : 0 ≤ T)
  [∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) false)]
  [∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) true)]
local notation "τ₀" => volume.restrict (Ioc 0 T)
local notation "U[" n "]" => cirPairedEnergyJet hν hr hT n
local notation "N[" n "," u "]" => cirPairedEnergyJetNorm hν hr hT n u
local notation "J[" b "," n "," u "]" => cirEnergyFibreSeq hν hr hT b n u

/-- Uniform light bound for one physical source. The arguments z and x are
the scalar and paired energy norms before any rescaling. -/
noncomputable def cirLightPhysicalSourceBound (ν rate : ℝ) (n : ℕ) (D A z x : ℝ) :=
  cirFirstOrderSourceBound (n+1) D A (cirLightFibreProductBound (n+1)
    (cirScalarBandJetBudget*z) (cirEnergyFibreBound ν rate false*x) x)

/-- Uniform heavy bound with one fewer derivative. -/
noncomputable def cirHeavyPhysicalSourceBound (ν rate : ℝ) (n : ℕ) (D A z x : ℝ) :=
  cirFirstOrderSourceBound n D A (cirHeavyFibreProductBound (n+1)
    (cirScalarBandJetBudget*z) (cirEnergyFibreBound ν rate true*x))

/-- The order s = n+1 multiplier applied to a paired energy state yields an
order n normalized source for any bounded first-order price operator. -/
theorem cirPairedEnergyJet_firstOrderSource (n : ℕ) (hn : 2 ≤ n)
    (z : cirScalarBochnerJetDomain hT (n+1)) (u : U[n])
    {b c : ℕ → ℝ → ℝ → ℝ} {D A : ℝ}
    (hb : IsCIRBoundedPriceJet τ₀ b (n+1) D) (hc : IsCIRBoundedPriceJet τ₀ c (n+1) A) :
    HasCIRTwoWeightPivotSource hν hr (cirScalarBochnerJet hT (n+1) z)
      J[false,n+1,u.val.1] J[true,n,u.val.2] n b c
      (cirLightPhysicalSourceBound ν rate n D A (cirScalarTimeJetNorm (s := n+1) hT z) N[n,u])
      (cirHeavyPhysicalSourceBound ν rate n D A (cirScalarTimeJetNorm (s := n+1) hT z) N[n,u]) :=
  exists_cirTwoWeightPivotSource hν hr (cirPairedEnergyJet_scalarProduct hν hr hT n hn z u) hb hc

end DufetelleMath.MathematicalFinance
