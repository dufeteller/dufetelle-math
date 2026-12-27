/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPureSourceOperator
import DufetelleMath.MathematicalFinance.CIRProductSourceOperator

/-! Principal undifferentiated terms in the price and covariance fluxes. -/

open MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

/-- A larger uniform bound leaves the same coefficient jet admissible. -/
theorem IsCIRBoundedPriceJet.enlarge {τ : Measure ℝ} {b : ℕ → ℝ → ℝ → ℝ}
    {k : ℕ} {B C : ℝ} (h : IsCIRBoundedPriceJet τ b k B) (hle : B ≤ C) :
    IsCIRBoundedPriceJet τ b k C :=
  ⟨h.nonneg.trans hle, h.measurable,
    h.bound.mono fun _ ht i hi x => (ht i hi x).trans hle, h.deriv⟩

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (hT : 0 < T)
  [ι₀ : ∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) false)]
  [ι₁ : ∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) true)]

local notation "τ" => volume.restrict (Ioc 0 T)
local notation "K" => cirConstantCoefficientJet

/-- The order-zero terms of the two first-order channels define a linear pure
source and a bilinear product source. A bounded price jet through order n+1
suffices for the covariance coefficient. -/
theorem cirPrincipalSourceOperators (n : ℕ) (hn : 2 ≤ n) (a : ℝ)
    {c : ℕ → ℝ → ℝ → ℝ} {C : ℝ} (hc : IsCIRBoundedPriceJet τ c (n+1) C) :
    HasCIRPureSourceOperator hν hr hT n (K 0) (K a) (K 0) c
      (cirPairedPureSourceBudget hν hr n a 0 C) ∧
    HasCIRProductSourceOperator hν hr hT n (K 0) (K a) (K 0) c
      (cirPairedPhysicalSourceBudget ν rate n a 0 C) := by
  have h₀ := isCIRBoundedPriceJet_const τ (n+1) 0
  have h₁ := h₀.enlarge (abs_zero.le.trans (abs_nonneg a))
  have h₂ := h₀.enlarge (abs_zero.le.trans hc.nonneg)
  have ha : IsCIRBoundedPriceJet τ (K a) (n+1) (|a| * (1+0)) := by
    rw [add_zero, mul_one]
    exact isCIRBoundedPriceJet_const τ (n+1) a
  have hc' : IsCIRBoundedPriceJet τ c (n+1) (C + (2 : ℝ)^(n+1)*(C*0)) := by
    rw [mul_zero, mul_zero, add_zero]
    exact hc
  constructor
  · refine hasCIRPureSourceOperator_of_bound hν hr hT n a 0 C (K 0) (K a) (K 0) c ?_
    intro z p
    obtain ⟨f₀,f₁,hf,ef,ef'⟩ := exists_cirPurePivotSource hν hr hT.le n z h₁ ha
    obtain ⟨g₀,g₁,hg,eg,eg'⟩ := exists_cirPurePivotSource hν hr hT.le n p h₂ hc'
    obtain ⟨U,hU,ex,ey⟩ := exists_cirPairedFluxJet_of_pivots hν hr n hf hg
    exact ⟨U,f₀,g₀,f₁,g₁,hU,ex,ey,ef,ef',eg,eg'⟩
  · refine hasCIRProductSourceOperator_of_bound hν hr hT n a 0 C (K 0) (K a) (K 0) c ?_
    intro z p u
    exact hasCIRPairedPhysicalSource_of_pivots hν hr
      (cirPairedEnergyJet_firstOrderSource hν hr hT.le n hn z u h₁ ha)
      (cirPairedEnergyJet_firstOrderSource hν hr hT.le n hn p u h₂ hc')

end DufetelleMath.MathematicalFinance
