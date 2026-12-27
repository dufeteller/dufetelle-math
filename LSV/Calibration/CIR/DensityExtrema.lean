/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.DensityGrid

/-!
# Passing the pairwise comparison to true extrema of the price density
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

variable {h : ℝ} {i : ℕ} {k : ℤ}


theorem extrema {S : Set ℝ} (hs : S.Nonempty) (hp : 1 < p)
    (hpos : ∀ a ∈ S, 0 < a) {E : ℝ≥0∞} (he : E ≠ ∞)
    (h : ∀ b ∈ S, ∀ a ∈ S, ratio p b a ≤ E) :
    BddAbove S ∧ 0 < sInf S ∧ ratio p (sSup S) (sInf S) ≤ E := by
  obtain ⟨b,hb⟩ := hs
  have ht := zero_lt_one.trans hp
  have ht' := sub_pos.mpr hp
  have hh (x : ℝ) (hx : x ∈ S) (y : ℝ) (hy : y ∈ S) :
      x^p ≤ E.toReal * y^(p-1) := by
    have hu := ENNReal.toReal_mono he (h x hx y hy)
    have h₁ := hpos x hx
    have h₂ := hpos y hy
    rw [ratio,abs_of_pos h₁,ENNReal.toReal_ofReal (by positivity)] at hu
    exact (div_le_iff₀ (by positivity)).mp hu
  have hB : BddAbove S := by
    refine ⟨max 1 (E.toReal*b^(p-1)),fun x hx => ?_⟩
    rcases le_total x 1 with h₁|h₁
    · exact le_max_of_le_left h₁
    exact le_max_of_le_right ((rpow_one x).symm.trans_le
      ((rpow_le_rpow_of_exponent_le h₁ hp.le).trans (hh x hx b hb)))
  have hA : 0 ∈ lowerBounds S := fun y hy => (hpos y hy).le
  have ha := le_csInf ⟨b,hb⟩ hA
  have hu := (hpos b hb).trans_le (le_csSup hB hb)
  have hc : Continuous (fun x : ℝ => x^p) :=
    continuous_id.rpow_const (fun _ => Or.inr ht.le)
  have hd : Continuous (fun y : ℝ => E.toReal*y^(p-1)) :=
    continuous_const.mul (continuous_id.rpow_const (fun _ => Or.inr ht'.le))
  have hs (y : ℝ) (hy : y ∈ S) : (sSup S)^p ≤ E.toReal*y^(p-1) :=
    closure_minimal (s := S) (fun x hx => hh x hx y hy)
      (isClosed_le hc continuous_const) (csSup_mem_closure ⟨b,hb⟩ hB)
  have hl : (sSup S)^p ≤ E.toReal*(sInf S)^(p-1) :=
    closure_minimal (s := S) (fun y hy => hs y hy)
      (isClosed_le continuous_const hd) (csInf_mem_closure ⟨b,hb⟩ ⟨0,hA⟩)
  have hy : 0 < sInf S := ha.lt_of_ne (by
    intro hz
    rw [← hz,zero_rpow ht'.ne',mul_zero] at hl
    exact (rpow_pos_of_pos hu p).not_ge hl)
  refine ⟨hB,hy,?_⟩
  rw [ratio,abs_of_pos hu,← ENNReal.ofReal_toReal he]
  exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ (by positivity)).mpr hl)

end DensityWindow

end
end LSV.Calibration.CIR
