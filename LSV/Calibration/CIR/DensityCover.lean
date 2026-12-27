/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.DensityRescale

/-!
# Uniform covering estimate (3.3) and (15) for the scalar price law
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


def expense (d : ℝ) (S : Set ℝ) :=
  ENNReal.ofReal (sSup S * (sSup S/sInf S)^d)

theorem expense_eq {S : Set ℝ} (hs : S.Nonempty) (hb : BddAbove S) (ha : 0 < sInf S) (d : ℝ) :
    expense d S = ratio (1+d) (sSup S) (sInf S) := by
  obtain ⟨x,hx⟩ := hs
  have hl : BddBelow S := by
    by_contra hn
    rw [Real.sInf_of_not_bddBelow hn] at ha
    exact ha.false
  have hu := ha.trans_le ((csInf_le hl hx).trans (le_csSup hb hx))
  rw [expense,ratio,abs_of_pos hu,rpow_add hu,rpow_one,div_rpow hu.le ha.le,
    add_sub_cancel_left,mul_div_assoc]

structure Cover (T d h B : ℝ) (f : Field) : Prop where
  positive : 0 < h
  cover : ∀ z : Pt, z.1 ∈ Icc (1:ℝ) 2 → ∃ i : Fin (rows h), ∃ k : ℤ, z ∈ tile h i k
  enlarge : ∀ (i : ℕ) (k : ℤ), tile h i k ⊆ large h i k
  overlap : ∀ z : Pt, ∃ S : Finset ℤ, S.card ≤ 5 ∧
    ∀ (i : Fin (rows h)) (k : ℤ), z ∈ large h i k → k ∈ S
  bounds : ∀ R > 0, 2*R^2 ≤ T → ∀ i : Fin (rows h), ∀ k : ℤ,
    BddAbove (rangeOn R h f i k) ∧ 0 < sInf (rangeOn R h f i k)
  sum : ∀ R > 0, 2*R^2 ≤ T →
    (∑ i : Fin (rows h), ∑' k : ℤ, expense d (rangeOn R h f i k)) ≤ ENNReal.ofReal B

/-- The same grid and bound work at every scale and for every initial law. -/
theorem estimate_fifteen (A : Elliptic f T) (ht : 0 < T) (hd : 0 < d) :
    ∃ h B : ℝ, 0 < B ∧ ∀ {a : Field} (H : Elliptic a T), A.SameBounds H →
      ∀ {Q : ℝ → ProbabilityMeasure ℝ} (q : PriceDensity T Q),
      PriceEquation a T Q → Cover T d h B q.q := by
  have hp : 1 < 1+d := by linarith
  obtain ⟨l,M,hl,hl',hM,h⟩ := uniform A ht hp
  let r := l/2
  have hr := half_pos hl
  have hn : 0 < rows r := Nat.succ_pos _
  refine ⟨r,(rows r:ℝ)*(M/r),by unfold r; positivity,?_⟩
  intro a H he Q q hQ
  have hv (R : ℝ) (hR : 0 < R) (hT : 2*R^2 ≤ T) :
      Admissible (1+d) R (2*r) M q.q := by
    rw [show 2*r=l by unfold r; ring]
    exact h H he q hQ R hR hT
  have hr' : 2*r ≤ 1/4 := by unfold r; linarith
  refine ⟨hr,fun _ hz => covered hr hz,included hr,overlap hr,?_,?_⟩
  · intro R hR hT i k
    obtain ⟨E,hE,hh⟩ := hv R hR hT
    obtain ⟨_,hb,ha,_⟩ := tile_extrema q hr hr' hR hT i.isLt k hp hE hh
    exact ⟨hb,ha⟩
  intro R hR hT
  obtain ⟨E,hE,hh⟩ := hv R hR hT
  have hu (i : Fin (rows r)) :
      ∑' k : ℤ, expense d (rangeOn R r q.q i k) ≤ ENNReal.ofReal (M/r) := by
    refine le_trans (ENNReal.tsum_le_tsum fun k => ?_) (cost_sum hR hr hE)
    obtain ⟨hs,hb,ha,hc⟩ := tile_extrema q hr hr' hR hT i.isLt k hp hE hh
    exact (expense_eq hs hb ha d).trans_le hc
  refine le_trans (Finset.sum_le_sum (s := Finset.univ) fun i _ => hu i) ?_
  simp [ENNReal.ofReal_mul (Nat.cast_nonneg (rows r)),nsmul_eq_mul]

end DensityWindow

end
end LSV.Calibration.CIR
