/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.WeightedPriceSobolevBand

/-! Continuity in time of a scalar Sobolev observation on a unit price band. -/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff

set_option autoImplicit false

namespace DufetelleMath.Analysis

/-- Two continuous pivot traces satisfying the weak price derivative identity
at every time give a continuous time trace in the price-band supremum norm. -/
theorem exists_weightedPriceSobolevBandTrace {T : Type*} [TopologicalSpace T] [CompactSpace T]
    {w : ℝ → ℝ} (hw : Continuous w) (hp : ∀ x, 0 < w x) (a b : ℝ) (hb : 0 < b)
    (hB : ∀ x ∈ Ioc a (a+1), b ≤ w x)
    (c c' : C(T,Lp ℝ 2 (volume.withDensity (ENNReal.ofReal ∘ w))))
    (hD : ∀ (t : T) (φ : ℝ → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ x, c' t x*φ x) = -(∫ x, c t x*deriv φ x)) :
    ∃ F : C(T,C(Icc a (a+1),ℝ)), ‖F‖ ≤ (2*(Real.sqrt b)⁻¹)*max ‖c‖ ‖c'‖ ∧
      (∀ t, c t = 0 → c' t = 0 → F t = 0) ∧
      ∀ t, ∀ᵐ x ∂volume, ∀ hx : x ∈ Icc a (a+1), F t ⟨x,hx⟩ = c t x := by
  obtain ⟨S,hS,he⟩ := exists_weightedPriceSobolevBandOperator hw hp a b hb hB
  let G (t : T) : weightedPriceSobolevGraph hw hp := ⟨(c t,c' t), hD t⟩
  have hG : Continuous G := (c.continuous.prodMk c'.continuous).subtype_mk _
  let F : C(T,C(Icc a (a+1),ℝ)) := ⟨fun t => S (G t), S.continuous.comp hG⟩
  let K := (2*(Real.sqrt b)⁻¹)
  have hK : 0 ≤ K := by positivity
  refine ⟨F,(ContinuousMap.norm_le _ (mul_nonneg hK (le_trans (norm_nonneg c) (le_max_left _ _)))).mpr ?_, ?_, fun t => he (G t)⟩
  · intro t
    change ‖S (G t)‖ ≤ K*max ‖c‖ ‖c'‖
    have hGnorm : ‖G t‖ ≤ max ‖c‖ ‖c'‖ :=
      max_le_max (ContinuousMap.norm_coe_le_norm c t) (ContinuousMap.norm_coe_le_norm c' t)
    exact (S.le_opNorm _).trans (mul_le_mul hS hGnorm (norm_nonneg _) hK)
  · intro t h₀ h₁
    have hz : G t = 0 := Subtype.ext (Prod.ext h₀ h₁)
    change S (G t) = 0
    rw [hz,map_zero]

end DufetelleMath.Analysis
