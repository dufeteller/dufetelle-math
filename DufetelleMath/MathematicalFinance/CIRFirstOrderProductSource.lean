/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRTwoWeightPivotProduct
import DufetelleMath.MathematicalFinance.CIRFirstOrderFibreOperator

/-! First-order source terms built from the two compatible product jets. -/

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

variable {L : F →L[ℝ] E} {n : ℕ} {B C : ℝ}

/-- The output of weak Leibniz reconstruction gives the required compatible pair. -/
theorem isCIRFibreJetPair_of_product {z : J[ℝ]} {v w : J[E]} {v' w' : J[F]}
    (h : IsCIRUniformProductJet z v (n+1) B w) (h' : IsCIRUniformProductJet z v' n C w')
    (he : ∀ᵐ t ∂τ, ∀ i j : ℤ, ∀ d ≤ n, L ∘ w' i d t =ᵐ[volume] w j d t) :
    IsCIRFibreJetPair L w w' n (cirPriceBandReconstructionBound*B) (cirPriceBandReconstructionBound*C) :=
  ⟨h.fibreJet,h'.fibreJet,fun i => he.mono fun _ ht => ht i i⟩

/-- At each time and center the order-zero source is b ∂x + c applied to
the unweighted product, interpreted through its first two Leibniz coordinates. -/
def IsCIRProductSource (z : J[ℝ]) (v : J[E]) (b c : ℕ → ℝ → ℝ → ℝ) (u : J[E]) : Prop :=
  ∀ i : ℤ, ∀ᵐ t ∂τ, ∀ᵐ x ∂volume,
    u i 0 t x = b 0 t x • bochnerPriceJetProduct (z i) (v i) 1 t x
      + c 0 t x • bochnerPriceJetProduct (z i) (v i) 0 t x

private theorem productSource_zero {z : J[ℝ]} {v w u : J[E]} {b c : ℕ → ℝ → ℝ → ℝ}
    (h : IsCIRUniformProductJet z v (n+1) B w)
    (hu : ∀ i : ℤ, ∀ᵐ t ∂τ, ∀ᵐ x ∂volume,
      u i 0 t x = b 0 t x • w i 1 t x + c 0 t x • w i 0 t x) :
    IsCIRProductSource z v b c u := by
  intro i
  filter_upwards [hu i,(h.localJet i).2] with t ht et
  filter_upwards [ht,et.1 1 (Nat.succ_pos n),et.1 0 (Nat.zero_le _)] with x hx hx₁ hx₀
  exact hx.trans (congrArg₂ (· + ·) (congrArg (b 0 t x • ·) hx₁.symm)
    (congrArg (c 0 t x • ·) hx₀.symm))

variable [CompleteSpace E] [SeparableSpace E] [CompleteSpace F] [SeparableSpace F] [SFinite τ]

/-- A first-order normalized source uses one less derivative at each weight. -/
theorem HasCIRTwoWeightFibreProduct.exists_source {z : J[ℝ]} {v : J[E]} {v' : J[F]}
    (h : HasCIRTwoWeightFibreProduct z v v' L (n+1) B C)
    {b c : ℕ → ℝ → ℝ → ℝ} {D A : ℝ}
    (hb : IsCIRBoundedPriceJet τ b (n+1) D) (hc : IsCIRBoundedPriceJet τ c (n+1) A) :
    ∃ (u : J[E]) (u' : J[F]), IsCIRFibreJetPair L u u' n
        (cirFirstOrderFibreBudget (n+1) D A (cirPriceBandReconstructionBound*B))
        (cirFirstOrderFibreBudget n D A (cirPriceBandReconstructionBound*C)) ∧
      IsCIRProductSource z v b c u ∧ IsCIRProductSource z v' b c u' := by
  obtain ⟨w,w',hw,hw',he⟩ := h
  obtain ⟨u,u',hu,eu,eu'⟩ := (isCIRFibreJetPair_of_product hw hw' he).exists_firstOrder hb hc
  exact ⟨u,u',hu,productSource_zero hw eu,productSource_zero hw' eu'⟩

end DufetelleMath.MathematicalFinance
