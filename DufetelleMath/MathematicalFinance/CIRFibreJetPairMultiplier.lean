/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRFibreJetPairLinear
import DufetelleMath.MathematicalFinance.CIRSmoothFibreMultiplier

/-! Multiplication of compatible jets by a measurable coefficient smooth in price. -/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff InnerProductSpace

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] {τ : Measure ℝ}
local notation "μ[" i "]" => volume.withDensity (ENNReal.ofReal ∘ cirScalarPriceWeight i)
local notation "J[" H "]" => (∀ i : ℤ, ℕ → Lp (Lp H 2 (μ[i])) 2 τ)

variable [CompleteSpace E] [SeparableSpace E] [CompleteSpace F] [SeparableSpace F] [SFinite τ]
    {L : F →L[ℝ] E} {n : ℕ} {B C D : ℝ}

/-- The two jets multiplied by the same coefficient agree at every common order,
although only the order-zero equality has to be checked explicitly. -/
theorem IsCIRFibreJetPair.exists_smoothMul {v : J[E]} {v' : J[F]}
    (h : IsCIRFibreJetPair L v v' n B C) {b : ℕ → ℝ → ℝ → ℝ} (hb : IsCIRBoundedPriceJet τ b (n+1) D) :
    ∃ (w : J[E]) (w' : J[F]), IsCIRFibreJetPair L w w' n
        ((2 : ℝ)^(n+1)*(D*B)) ((2 : ℝ)^n*(D*C)) ∧
      (∀ i : ℤ, ∀ᵐ t ∂τ, ∀ d ≤ n+1, ∀ᵐ x ∂volume,
        w i d t x = vectorPriceJetProduct (fun k => b k t) (fun k => v i k t) d x) ∧
      ∀ i : ℤ, ∀ᵐ t ∂τ, ∀ d ≤ n, ∀ᵐ x ∂volume,
        w' i d t x = vectorPriceJetProduct (fun k => b k t) (fun k => v' i k t) d x := by
  have hc := hb.truncate (Nat.le_succ n)
  obtain ⟨w,hw,ew⟩ := h.light.exists_smoothMul b hb.nonneg hb.measurable hb.bound hb.deriv
  obtain ⟨w',hw',ew'⟩ := h.heavy.exists_smoothMul b hc.nonneg hc.measurable hc.bound hc.deriv
  refine ⟨w,w',isCIRFibreJetPair_of_zero hw hw' ?_,ew,ew'⟩
  intro i
  filter_upwards [h.agree i,ew i,ew' i] with t ht et et'
  filter_upwards [ht 0 (Nat.zero_le _),et 0 (Nat.zero_le _),et' 0 (Nat.zero_le _)] with x hx ex ex'
  simp only [vectorPriceJetProduct,Nat.choose_zero_right,Nat.cast_one,Nat.zero_add,
    Nat.sub_zero,Finset.sum_range_one,one_smul] at ex ex'
  exact (congrArg L ex').trans ((map_smul L _ _).trans ((congrArg (b 0 t x • ·) hx).trans ex.symm))

end DufetelleMath.MathematicalFinance
