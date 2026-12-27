/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.DensityEnvelope

/-!
# Uniform moment of the ratio of a shifted density to the unshifted one
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5.Parabolic (Field Pt)
open LSV.Interval (PriceDensity)
open V5 (Elliptic PriceEquation band slab bell start Transitions scoreCost)
namespace DensityWindow

variable {a f : Field} {T p R d θ c C L B x y t : ℝ} {Q : ℝ → ProbabilityMeasure ℝ}
  {q : PriceDensity T Q} {z u v : Pt}


def Admissible (p R d B : ℝ) (q : Field) : Prop :=
  ∃ E : ℝ → ℝ≥0∞, (∫⁻ y : ℝ, E y) ≤ ENNReal.ofReal (B*R) ∧
    ∀ z : Pt, z.1 ∈ band R → ∀ u ∈ slab z (d*R), ∀ v ∈ slab z (d*R),
      ratio p (R*q u) (R*q v) ≤ E z.2

theorem uniform (A : Elliptic f T) (ht : 0 < T) (hp : 1 < p) :
    ∃ d B : ℝ, 0 < d ∧ d ≤ 1/4 ∧ 0 < B ∧ ∀ {a : Field} (H : Elliptic a T),
      A.SameBounds H → ∀ {Q : ℝ → ProbabilityMeasure ℝ} (q : PriceDensity T Q),
      PriceEquation a T Q → ∀ R > 0, 2*R^2 ≤ T → Admissible p R d B q.q := by
  obtain ⟨c,C,hc,hC,hG⟩ := A.uniform_transitions ht
  have hp' := zero_lt_one.trans hp
  have : 0 < 1/p := by positivity
  obtain ⟨θ,hθ',hθ₁⟩ := exists_between (by linarith : 1-1/p < 1)
  have hθ : 0 < θ := lt_trans (sub_pos.mpr ((div_lt_iff₀ hp').mpr (by linarith))) hθ'
  have hg := V5.tail_exponent hp hθ'
  obtain ⟨d,L,hd,hd',hL,h⟩ := V5.comparison_window hc hC hθ hθ₁
  refine ⟨d,L^((p-1)/θ)*V5.bellMass c C (p-(p-1)/θ),hd,hd',?_,?_⟩
  · unfold V5.bellMass
    positivity
  intro a H he Q q hQ R hR hT
  have G := hG H he
  refine ⟨major c C R L p θ (Q 0),(major_mass hc hC hL hp hθ' hR _).le,?_⟩
  exact fun _ hz _ hu _ hv => mixture H G q hQ hR hT hz hd hd' (h G R hR hT)
    hL hp hθ hθ' hu hv

theorem Admissible.shift (h : Admissible p R d B q.q) (hR : 0 < R) (hd : 0 < d)
    (ht : t ∈ band R) (ht' : t ∈ Ioc 0 T) (hx : |x| ≤ d*R) :
    (∫⁻ y : ℝ, ratio p (q.q (t,y+x)) (q.q (t,y))) ≤ ENNReal.ofReal B := by
  obtain ⟨E,hE,hh⟩ := h
  apply (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hR).ne'
    ENNReal.ofReal_ne_top).mp
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,← ENNReal.ofReal_mul hR.le,mul_comm R]
  refine le_trans (lintegral_mono fun y => ?_) hE
  rw [← ratio_scale hR (q.positive t ht' (y+x)) (q.positive t ht' y)]
  have he := mul_pos hd hR
  obtain ⟨hl,hu⟩ := abs_le.mp hx
  exact hh (t,y) ht (t,y+x)
    ⟨⟨sub_le_self _ (sq_nonneg _),le_rfl⟩,by dsimp; linarith,by dsimp; linarith⟩ (t,y)
    ⟨⟨sub_le_self _ (sq_nonneg _),le_rfl⟩,by dsimp; linarith,by dsimp; linarith⟩

end DensityWindow

end
end LSV.Calibration.CIR
