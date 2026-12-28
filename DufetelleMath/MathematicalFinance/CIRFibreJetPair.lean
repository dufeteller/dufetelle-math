/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRTwoWeightFibreProduct

/-! Two families of normalized sections connected by a factor observation. -/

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

/-- Two uniform weak jets related on every common order, with one extra
price derivative on the light side. -/
structure IsCIRFibreJetPair (L : F →L[ℝ] E) (v : J[E]) (v' : J[F]) (n : ℕ) (B C : ℝ) : Prop where
  light : IsCIRFibreJet v (n+1) B
  heavy : IsCIRFibreJet v' n C
  agree : ∀ i : ℤ, ∀ᵐ t ∂τ, ∀ d ≤ n, L ∘ v' i d t =ᵐ[volume] v i d t

variable [CompleteSpace E] [SeparableSpace E] [CompleteSpace F] [SeparableSpace F]
    {L : F →L[ℝ] E} {n : ℕ} {B C : ℝ}

/-- The shared values of two weak jets force all their common coordinates to agree. -/
theorem isCIRFibreJetPair_of_zero {v : J[E]} {v' : J[F]}
    (hv : IsCIRFibreJet v (n+1) B) (hv' : IsCIRFibreJet v' n C)
    (h : ∀ i : ℤ, ∀ᵐ t ∂τ, L ∘ v' i 0 t =ᵐ[volume] v i 0 t) :
    IsCIRFibreJetPair L v v' n B C := by
  refine ⟨hv,hv',?_⟩
  intro i
  filter_upwards [hv.tests i,hv'.tests i,h i] with t ht ht' he
  exact weakPriceJet_map_ae L (fun k => v' i k t) (fun k => v i k t)
    (fun d _ => locallyIntegrable_priceSection (continuous_cirScalarPriceWeight i)
      (cirScalarPriceWeight_pos i) (v' i d t))
    (fun d _ => locallyIntegrable_priceSection (continuous_cirScalarPriceWeight i)
      (cirScalarPriceWeight_pos i) (v i d t)) ht' (fun d hd => ht d (by omega)) he

/-- Bounded measurable price multipliers with a classical price jet. No
continuity in time or derivative above order n is required. -/
structure IsCIRBoundedPriceJet (τ : Measure ℝ) (b : ℕ → ℝ → ℝ → ℝ) (n : ℕ) (B : ℝ) : Prop where
  nonneg : 0 ≤ B
  measurable : ∀ d ≤ n, Measurable (fun z : ℝ × ℝ => b d z.1 z.2)
  bound : ∀ᵐ t ∂τ, ∀ d ≤ n, ∀ x, |b d t x| ≤ B
  deriv : ∀ᵐ t ∂τ, ∀ d < n, ∀ x, HasDerivAt (b d t) (b (d+1) t x) x

theorem IsCIRBoundedPriceJet.truncate {b : ℕ → ℝ → ℝ → ℝ} (h : IsCIRBoundedPriceJet τ b n B)
    {m : ℕ} (hm : m ≤ n) : IsCIRBoundedPriceJet τ b m B :=
  ⟨h.nonneg,fun d hd => h.measurable d (hd.trans hm),
    h.bound.mono fun _ ht d hd => ht d (hd.trans hm),
    h.deriv.mono fun _ ht d hd => ht d (hd.trans_le hm)⟩

theorem IsCIRBoundedPriceJet.derivative {b : ℕ → ℝ → ℝ → ℝ} (h : IsCIRBoundedPriceJet τ b (n+1) B) :
    IsCIRBoundedPriceJet τ (fun d => b (d+1)) n B :=
  ⟨h.nonneg,fun d hd => h.measurable (d+1) (Nat.succ_le_succ hd),
    h.bound.mono fun _ ht d hd => ht (d+1) (Nat.succ_le_succ hd),
    h.deriv.mono fun _ ht d hd => ht (d+1) (Nat.succ_lt_succ hd)⟩

end DufetelleMath.MathematicalFinance
