/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.WeakPriceJetMap
import DufetelleMath.MathematicalFinance.CIRWeakProductJet

/-! Compatibility of reconstructed product coordinates under changes of center and weight. -/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff InnerProductSpace

set_option autoImplicit false
set_option Elab.async false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace E] [SeparableSpace E] [CompleteSpace F] [SeparableSpace F]
    {τ : Measure ℝ} {i j : ℤ} {n m : ℕ} {B C : ℝ}
local notation "μ[" i "]" => volume.withDensity (ENNReal.ofReal ∘ cirScalarPriceWeight i)
local notation "V[" H "," i "]" => (Lp (Lp H 2 (μ[i])) 2 τ : Type _)

omit [CompleteSpace E] [SeparableSpace E] in
/-- The undifferentiated representative is the ordinary scalar times fibre product. -/
theorem IsCIRWeakProductJet.zero_ae {u : ℕ → V[ℝ,i]} {v w : ℕ → V[E,i]}
    (h : IsCIRWeakProductJet i u v n B w) :
    ∀ᵐ t ∂τ, ∀ᵐ x ∂volume, w 0 t x = u 0 t x • v 0 t x := by
  filter_upwards [h.2] with t ht
  filter_upwards [ht.1 0 (Nat.zero_le _)] with x hx
  simpa only [bochnerPriceJetProduct,vectorPriceJetProduct,Nat.choose_zero_right,Nat.cast_one,
    Nat.zero_add,Nat.sub_zero,Finset.sum_range_one,one_smul] using hx.symm

/-- Agreement at order zero propagates to all common orders. The identity
operator compares centers while the factor restriction compares weights. -/
theorem IsCIRWeakProductJet.map_ae {u : ℕ → V[ℝ,i]} {v w : ℕ → V[E,i]}
    {u' : ℕ → V[ℝ,j]} {v' w' : ℕ → V[F,j]}
    (h : IsCIRWeakProductJet i u v n B w) (h' : IsCIRWeakProductJet j u' v' m C w')
    (L : E →L[ℝ] F) (hn : n ≤ m)
    (hu : ∀ᵐ t ∂τ, u 0 t =ᵐ[volume] u' 0 t)
    (hv : ∀ᵐ t ∂τ, (L ∘ v 0 t) =ᵐ[volume] v' 0 t) :
    ∀ᵐ t ∂τ, ∀ d ≤ n, (L ∘ w d t) =ᵐ[volume] w' d t := by
  filter_upwards [h.2,h'.2,h.zero_ae,h'.zero_ae,hu,hv] with t ht ht' e e' e₁ e₂
  refine weakPriceJet_map_ae L (fun k => w k t) (fun k => w' k t)
    (fun d _ => locallyIntegrable_priceSection (continuous_cirScalarPriceWeight i)
      (cirScalarPriceWeight_pos i) (w d t))
    (fun d _ => locallyIntegrable_priceSection (continuous_cirScalarPriceWeight j)
      (cirScalarPriceWeight_pos j) (w' d t)) ht.2 (fun d hd => ht'.2 d (hd.trans_le hn)) ?_
  filter_upwards [e,e',e₁,e₂] with x ex ex' hx hy
  exact (congrArg L ex).trans ((map_smul L _ _).trans
    ((congrArg₂ (fun (a : ℝ) (z : F) => a • z) hx hy).trans ex'.symm))

/-- The different smooth weights in price give the same unweighted jet. -/
theorem IsCIRWeakProductJet.center_ae {u : ℕ → V[ℝ,i]} {v w : ℕ → V[E,i]}
    {u' : ℕ → V[ℝ,j]} {v' w' : ℕ → V[E,j]}
    (h : IsCIRWeakProductJet i u v n B w) (h' : IsCIRWeakProductJet j u' v' n C w')
    (hu : ∀ᵐ t ∂τ, u 0 t =ᵐ[volume] u' 0 t)
    (hv : ∀ᵐ t ∂τ, v 0 t =ᵐ[volume] v' 0 t) :
    ∀ᵐ t ∂τ, ∀ d ≤ n, w d t =ᵐ[volume] w' d t :=
  h.map_ae h' (ContinuousLinearMap.id ℝ E) le_rfl hu hv

end DufetelleMath.MathematicalFinance
