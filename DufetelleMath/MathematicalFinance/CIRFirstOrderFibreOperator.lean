/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRFibreJetPairMultiplier

/-! First-order price operators on normalized two-weight fibre jets. -/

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

/-- The order-dependent estimate for the operator b ∂x + c. -/
noncomputable def cirFirstOrderFibreBudget (n : ℕ) (D A B : ℝ) :=
  (2 : ℝ)^n*(D*B) + (2 : ℝ)^n*(A*B)

omit [InnerProductSpace ℝ E] [CompleteSpace E] [SeparableSpace E] [SFinite τ] in
private theorem addPriceSections {i : ℤ} (u v : Lp (Lp E 2 (μ[i])) 2 τ) :
    ∀ᵐ t ∂τ, ∀ᵐ x ∂volume, (u+v) t x = u t x + v t x := by
  have ha : volume ≪ μ[i] :=
    withDensity_absolutelyContinuous' (continuous_cirScalarPriceWeight i).measurable.ennreal_ofReal.aemeasurable
      (ae_of_all _ fun x => (ENNReal.ofReal_pos.mpr (cirScalarPriceWeight_pos i x)).ne')
  filter_upwards [Lp.coeFn_add u v] with t ht
  rw [ht]
  exact ha.ae_eq (Lp.coeFn_add _ _)

omit [CompleteSpace E] [SeparableSpace E] [SFinite τ] in
private theorem firstOrder_representative {u v w : J[E]} {b c : ℕ → ℝ → ℝ → ℝ}
    (hu : ∀ i : ℤ, ∀ᵐ t ∂τ, ∀ d ≤ n, ∀ᵐ x ∂volume,
      u i d t x = vectorPriceJetProduct (fun k => b k t) (fun k => w i (k+1) t) d x)
    (hv : ∀ i : ℤ, ∀ᵐ t ∂τ, ∀ d ≤ n, ∀ᵐ x ∂volume,
      v i d t x = vectorPriceJetProduct (fun k => c k t) (fun k => w i k t) d x) :
    ∀ i : ℤ, ∀ᵐ t ∂τ, ∀ᵐ x ∂volume,
      (u i 0 + v i 0) t x = b 0 t x • w i 1 t x + c 0 t x • w i 0 t x := by
  intro i
  filter_upwards [hu i,hv i,addPriceSections (i := i) (u i 0) (v i 0)] with t ht et ha
  filter_upwards [ht 0 (Nat.zero_le _),et 0 (Nat.zero_le _),ha] with x hx ex he
  simp only [vectorPriceJetProduct,Nat.choose_zero_right,Nat.cast_one,Nat.zero_add,
    Nat.sub_zero,Finset.sum_range_one,one_smul] at hx ex
  exact he.trans (congrArg₂ (· + ·) hx ex)

/-- First-order price fluxes for compatible light and heavy states. The coefficients
may depend measurably on time. No derivative above the output order is used. -/
theorem IsCIRFibreJetPair.exists_firstOrder {v : J[E]} {v' : J[F]} {A : ℝ}
    (h : IsCIRFibreJetPair L v v' (n+1) B C) {b c : ℕ → ℝ → ℝ → ℝ}
    (hb : IsCIRBoundedPriceJet τ b (n+1) D) (hc : IsCIRBoundedPriceJet τ c (n+1) A) :
    ∃ (w : J[E]) (w' : J[F]), IsCIRFibreJetPair L w w' n
        (cirFirstOrderFibreBudget (n+1) D A B) (cirFirstOrderFibreBudget n D A C) ∧
      (∀ i : ℤ, ∀ᵐ t ∂τ, ∀ᵐ x ∂volume,
        w i 0 t x = b 0 t x • v i 1 t x + c 0 t x • v i 0 t x) ∧
      ∀ i : ℤ, ∀ᵐ t ∂τ, ∀ᵐ x ∂volume,
        w' i 0 t x = b 0 t x • v' i 1 t x + c 0 t x • v' i 0 t x := by
  obtain ⟨p,p',hp,ep,ep'⟩ := h.derivative.exists_smoothMul hb
  obtain ⟨q,q',hq,eq,eq'⟩ := (h.truncate (Nat.le_succ n)).exists_smoothMul hc
  exact ⟨_,_,hp.add hq,firstOrder_representative (w := v) (b := b) (c := c) ep eq,
    firstOrder_representative (w := v') (b := b) (c := c) ep' eq'⟩

end DufetelleMath.MathematicalFinance
