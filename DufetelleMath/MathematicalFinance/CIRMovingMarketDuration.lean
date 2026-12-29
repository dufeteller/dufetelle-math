/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingMarketInterval

/-! A positive time window computed from the low order market data. The resulting inverse includes all shorter initial intervals. -/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
namespace DufetelleMath.MathematicalFinance
open DufetelleMath.Analysis

variable {n : ℕ} {a₀ a₁ r B ν rate ξ b T : ℝ} (hν : 1 < ν) (hr : 0 < rate)
  {a ρ : Icc (0:ℝ) T → ℝ → ℝ}
  (h : CIRMovingMarketData n a ρ a₀ a₁ r)
  (hb : CIRMovingMarketBounds a ρ b ν rate ξ B)
local notation "Θ" => Icc (0:ℝ) T
local notation "U" => BoundedContinuousFunction ℝ ℝ
local notation "τ₀" => cirMovingCommonDuration hν hr a₀ a₁ r B ξ
local notation "ι[" t "]" => cirMovingInitialInclusion t

def HasCIRMovingLocalMarketInverse : Prop :=
  ∃ (M : ℝ) (hw : CIRMovingMarketBounds a ρ b ν rate ξ M) (t : Θ),
    0 < t.val ∧ ∃ ht : t.val ≤ cirMovingCommonDuration hν hr a₀ a₁ r M ξ,
      HasCIRMovingMarketInverse hν hr (h.initial t) (hw.initial t) ht

include h in
theorem cirMovingMarket_positiveWindow (hT : 0 < T) :
    ∃ t : Θ, 0 < t.val ∧ t.val ≤ τ₀ := by
  have hp := cirMovingCommonDuration_pos (B := B) (ξ := ξ) hν hr (h.surface ⟨0,le_rfl,hT.le⟩)
  have he := lt_min hT hp
  exact ⟨⟨min T τ₀,he.le,min_le_left _ _⟩,he,min_le_right _ _⟩

theorem cirMovingMarket_localInverse (hT : 0 < T) (hξ : 0 < ξ)
    (A A' : C(Θ,U)) (ha : ∀ t x, A t x = a t x) (hd : ∀ t x, A' t x = deriv (a t) x) :
    HasCIRMovingLocalMarketInverse (b := b) (ξ := ξ) hν hr h := by
  obtain ⟨M,_,hw⟩ := exists_cirMovingMarketBounds h.low b ν rate ξ
  obtain ⟨t,ht,ht'⟩ := cirMovingMarket_positiveWindow (B := M) (ξ := ξ) hν hr h hT
  let e : C(Icc (0:ℝ) t.val, Θ) := ⟨ι[t],continuous_subtype_val.subtype_mk _⟩
  refine ⟨M,hw,t,ht,ht',?_⟩
  exact cirMovingMarketInverse hν hr (h.initial t) (hw.initial t) ht' ht.le hξ
    (A.comp e) (A'.comp e) (fun u => ha (e u)) (fun u => hd (e u))

end DufetelleMath.MathematicalFinance
