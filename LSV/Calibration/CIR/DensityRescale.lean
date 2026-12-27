/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.DensityCells
import LSV.Calibration.CIR.DensityExtrema

/-!
# Bounds for the rescaled mixture on each enlarged grid rectangle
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


def physical (R : ℝ) (z : Pt) : Pt := (z.1*R^2,z.2*R)
def reduced (R : ℝ) (f : Field) (z : Pt) := R * f (physical R z)
def rangeOn (R h : ℝ) (f : Field) (i : ℕ) (k : ℤ) := reduced R f '' large h i k

theorem physical_mem (hh : 0 < h) (hR : 0 < R) (hz : z ∈ large h i k)
    (hy : y ∈ cell R h k) :
    physical R z ∈ slab (topTime h i * R^2,y) (2*h*R) := by
  obtain ⟨⟨hl,hu⟩,ha,hb⟩ := hz
  obtain ⟨hy₁,hy₂⟩ := hy
  simp only [physical,slab,mem_prod,mem_Icc]
  have hc := mul_pos hh hR
  exact ⟨⟨by linarith [mul_le_mul_of_nonneg_right hl (sq_nonneg R)],
    mul_le_mul_of_nonneg_right hu (sq_nonneg R)⟩,
    by linarith [mul_le_mul_of_nonneg_right ha hR.le],
    by linarith [mul_le_mul_of_nonneg_right hb hR.le]⟩

theorem top_band (hh : 0 < h) (hi : i < rows h) (R : ℝ) :
    topTime h i * R^2 ∈ band R := by
  obtain ⟨hl,hu⟩ := top_range hh hi
  exact ⟨le_mul_of_one_le_left (sq_nonneg _) hl,mul_le_mul_of_nonneg_right hu (sq_nonneg _)⟩

theorem tile_extrema (q : PriceDensity T Q) (hh : 0 < h) (hd : 2*h ≤ 1/4) (hR : 0 < R)
    (ht : 2*R^2 ≤ T) (hi : i < rows h) (k : ℤ) (hp : 1 < p)
    {E : ℝ → ℝ≥0∞} (hE : (∫⁻ y, E y) ≤ ENNReal.ofReal (B*R))
    (hpair : ∀ z : Pt, z.1 ∈ band R → ∀ u ∈ slab z (2*h*R), ∀ v ∈ slab z (2*h*R),
      ratio p (R*q.q u) (R*q.q v) ≤ E z.2) :
    let S := rangeOn R h q.q i k
    S.Nonempty ∧ BddAbove S ∧ 0 < sInf S ∧ ratio p (sSup S) (sInf S) ≤ localCost E R h k := by
  intro S
  have he : S.Nonempty :=
    ⟨_,(topTime h i,k*h),⟨⟨sub_le_self _ (sq_nonneg _),le_rfl⟩,sub_le_self _ hh.le,
      le_add_of_nonneg_right (by positivity)⟩,rfl⟩
  have hc : localCost E R h k ≠ ∞ :=
    ((ENNReal.le_tsum (f := localCost E R h) k).trans_lt
      ((cost_sum hR hh hE).trans_lt ENNReal.ofReal_lt_top)).ne
  refine ⟨he,extrema he hp ?_ hc ?_⟩
  · rintro _ ⟨z,hz,rfl⟩
    have hu := top_range hh hi
    have hl := hz.1.1
    have h₀ : 0 < z.1 := by
      nlinarith [hu.1,mul_nonneg (by positivity : 0 ≤ 2*h) (sub_nonneg.mpr hd)]
    exact mul_pos hR (q.positive _ ⟨mul_pos h₀ (sq_pos_of_pos hR),
      (mul_le_mul_of_nonneg_right (hz.1.2.trans hu.2) (sq_nonneg R)).trans ht⟩ _)
  rintro _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩
  exact cost_bound hR hh fun y hy => hpair (topTime h i * R^2,y) (top_band hh hi R)
    _ (physical_mem hh hR hu hy) _ (physical_mem hh hR hv hy)

end DensityWindow

end
end LSV.Calibration.CIR
