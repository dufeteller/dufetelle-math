/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRFirstOrderProductSource

/-! Reconstruction of each normalized first-order source in the physical pivots. -/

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
local notation "C" => cirPriceBandReconstructionBound

/-- The order-zero value of a physical source, stated through the factor
sections and the first two weak Leibniz coordinates of its product. -/
def IsCIRPivotSource (z : Z) (v : X[heavy]) (b c : ℕ → ℝ → ℝ → ℝ) (u : Y[heavy]) : Prop :=
  ∀ i : ℤ, ∀ᵐ t ∂τ, ∀ᵐ x ∂volume,
    S[(i : ℝ),heavy] (u i 0 t) x = b 0 t x • bochnerPriceJetProduct (z i) (v i) 1 t x
      + c 0 t x • bochnerPriceJetProduct (z i) (v i) 0 t x

theorem IsCIRProductSource.toPivot {z : Z} {v u : X[heavy]} {b c : ℕ → ℝ → ℝ → ℝ}
    (hu : IsCIRProductSource z v b c u) :
    IsCIRPivotSource hν hr heavy z v b c (cirFibrePivotJet hν hr heavy u) := by
  intro i
  filter_upwards [hu i,cirFibrePivotTimeInverse_section_ae hν hr (i : ℝ) heavy (u i 0)] with t ht he
  filter_upwards [ht] with x hx
  exact (congrArg (fun p : F[(i : ℝ),heavy] => p x) he).trans hx

variable [∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) false)]
    [∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) true)]

/-- Inverse factor sections carry a compatible pair to a compatible pivot jet. -/
theorem isCIRTwoWeightPivotJet_of_pair {v : X[false]} {v' : X[true]}
    {B₀ B₁ : ℝ} (h : IsCIRFibreJetPair R v v' n B₀ B₁) :
    IsCIRTwoWeightPivotJet (cirFibrePivotJet hν hr false v)
      (cirFibrePivotJet hν hr true v') n B₀ B₁ :=
  ⟨isCIRPivotJet_of_fibres hν hr false h.light,isCIRPivotJet_of_fibres hν hr true h.heavy,
    cirFibrePivotJet_restrictHeavy_ae hν hr (ae_all_iff.2 h.agree)⟩

/-- Uniform budget after reconstruction of the normalized, first-order source. -/
noncomputable def cirFirstOrderSourceBound (n : ℕ) (D A B : ℝ) :=
  cirFirstOrderFibreBudget n D A (C*B)

/-- Reconstruct the derivative and value terms of one normalized flux in both
physical joint pivots, retaining the formula in the original coordinates. -/
theorem exists_cirTwoWeightPivotSource [SFinite τ]
    {z : Z} {v : X[false]} {v' : X[true]} {B₀ B₁ D A : ℝ}
    (h : HasCIRTwoWeightFibreProduct z v v' R (n+1) B₀ B₁) {b c : ℕ → ℝ → ℝ → ℝ}
    (hb : IsCIRBoundedPriceJet τ b (n+1) D) (hc : IsCIRBoundedPriceJet τ c (n+1) A) :
    ∃ (u : Y[false]) (u' : Y[true]), IsCIRTwoWeightPivotJet u u' n
        (cirFirstOrderSourceBound (n+1) D A B₀) (cirFirstOrderSourceBound n D A B₁) ∧
      IsCIRPivotSource hν hr false z v b c u ∧ IsCIRPivotSource hν hr true z v' b c u' := by
  let _ : IsFiniteMeasure (γ[false]) := cirFactorEnergyMeasure_finite hν hr false
  let _ : IsFiniteMeasure (γ[true]) := cirFactorEnergyMeasure_finite hν hr true
  obtain ⟨u,u',hu,eu,eu'⟩ := h.exists_source hb hc
  exact ⟨_,_,isCIRTwoWeightPivotJet_of_pair hν hr hu,
    IsCIRProductSource.toPivot hν hr false eu,IsCIRProductSource.toPivot hν hr true eu'⟩

end DufetelleMath.MathematicalFinance
