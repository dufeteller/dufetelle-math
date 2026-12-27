/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.DensityGrid

/-!
# Discrete summation by averaging over disjoint price intervals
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


def cell (R h : ℝ) (k : ℤ) := Ioc (k*(h*R)) (k*(h*R)+h*R)

theorem disjoint (hR : 0 < R) (hh : 0 < h) :
    Pairwise (Function.onFun Disjoint (cell R h)) := by
  have he (k j : ℤ) (hk : k < j) : Disjoint (cell R h k) (cell R h j) := by
    have hu : (k : ℝ)+1 ≤ j := by exact_mod_cast (show k+1 ≤ j by omega)
    rw [Set.disjoint_left]
    intro x hx hy
    exact (not_lt.mpr hx.2) (lt_of_le_of_lt (by
      linarith [mul_le_mul_of_nonneg_right hu (mul_pos hh hR).le] :
      (k:ℝ)*(h*R)+h*R ≤ j*(h*R)) hy.1)
  exact fun k j h => (lt_or_gt_of_ne h).elim (he k j) fun hj => (he j k hj).symm

def localCost (E : ℝ → ℝ≥0∞) (R h : ℝ) (k : ℤ) :=
  (∫⁻ y in cell R h k, E y) / ENNReal.ofReal (h*R)

theorem cost_sum (hR : 0 < R) (hh : 0 < h) {E : ℝ → ℝ≥0∞}
    (hi : (∫⁻ y, E y) ≤ ENNReal.ofReal (B*R)) :
    ∑' k : ℤ, localCost E R h k ≤ ENNReal.ofReal (B/h) := by
  have hc := mul_pos hh hR
  unfold localCost
  simp only [div_eq_mul_inv,ENNReal.tsum_mul_right]
  rw [← lintegral_iUnion (s := cell R h) (fun _ => measurableSet_Ioc) (disjoint hR hh),
    ← div_eq_mul_inv,ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr hc).ne' ENNReal.ofReal_ne_top]
  refine (setLIntegral_le_lintegral _ _).trans (hi.trans_eq ?_)
  rw [← ENNReal.ofReal_mul' hc.le]
  congr 1
  field_simp

theorem cost_bound (hR : 0 < R) (hh : 0 < h) {E : ℝ → ℝ≥0∞} {a : ℝ≥0∞}
    (ha : ∀ y ∈ cell R h k, a ≤ E y) : a ≤ localCost E R h k := by
  have hc := mul_pos hh hR
  rw [localCost,ENNReal.le_div_iff_mul_le (.inl (ENNReal.ofReal_pos.mpr hc).ne')
    (.inl ENNReal.ofReal_ne_top)]
  have he : a * ENNReal.ofReal (h*R) = ∫⁻ _ in cell R h k, a := by
    rw [setLIntegral_const,cell,Real.volume_Ioc,add_sub_cancel_left]
  rw [he]
  exact lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioc).mono ha)

end DensityWindow

end
end LSV.Calibration.CIR
