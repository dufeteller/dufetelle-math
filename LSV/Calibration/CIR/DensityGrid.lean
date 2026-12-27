/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.DensityComparison

/-!
# A fixed backward parabolic grid and its enlarged windows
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


def rows (h : ℝ) := ⌊1/h^2⌋₊+1
def topTime (h : ℝ) (i : ℕ) := 2-i*h^2

def tile (h : ℝ) (i : ℕ) (k : ℤ) :=
  Icc (topTime h i-h^2) (topTime h i) ×ˢ Icc (k*h) (k*h+h)

def large (h : ℝ) (i : ℕ) (k : ℤ) :=
  Icc (topTime h i-(2*h)^2) (topTime h i) ×ˢ Icc (k*h-h) (k*h+2*h)

theorem top_range (hh : 0 < h) (hi : i < rows h) : topTime h i ∈ Icc (1:ℝ) 2 := by
  have hn : i ≤ ⌊1/h^2⌋₊ := Nat.le_of_lt_succ hi
  have ha := (Nat.cast_le.mpr hn).trans (Nat.floor_le (by positivity : 0 ≤ 1/h^2))
  unfold topTime
  exact ⟨by linarith [(le_div_iff₀ (by positivity : 0 < h^2)).mp ha],
    sub_le_self _ (by positivity)⟩

theorem included (hh : 0 < h) (i : ℕ) (k : ℤ) : tile h i k ⊆ large h i k :=
  Set.prod_mono (Icc_subset_Icc (by nlinarith [sq_nonneg h]) le_rfl)
    (Icc_subset_Icc (by linarith) (by linarith))

theorem covered (hh : 0 < h) (hz : z.1 ∈ Icc (1:ℝ) 2) :
    ∃ i : Fin (rows h), ∃ k : ℤ, z ∈ tile h i k := by
  let i := ⌊(2-z.1)/h^2⌋₊
  have hi : i < rows h := Nat.lt_succ_of_le (Nat.floor_mono
    (div_le_div_of_nonneg_right (by linarith [hz.1]) (sq_nonneg h)))
  have ht := Nat.floor_le (div_nonneg (sub_nonneg.mpr hz.2) (sq_nonneg h))
  have hl := Nat.lt_floor_add_one ((2-z.1)/h^2)
  have hc : 0 < h^2 := by positivity
  refine ⟨⟨i,hi⟩,⌊z.2/h⌋,?_,?_⟩
  · simp only [mem_Icc,topTime,i]
    constructor <;> linarith [(le_div_iff₀ hc).mp ht,(div_lt_iff₀ hc).mp hl]
  exact ⟨(le_div_iff₀ hh).mp (Int.floor_le _),
    by linarith [(div_lt_iff₀ hh).mp (Int.lt_floor_add_one (z.2/h))]⟩

theorem overlap (hh : 0 < h) (z : Pt) :
    ∃ S : Finset ℤ, S.card ≤ 5 ∧
      ∀ (i : Fin (rows h)) (k : ℤ), z ∈ large h i k → k ∈ S := by
  let n := ⌊z.2/h⌋
  refine ⟨Finset.Icc (n-2) (n+2),?_,?_⟩
  · rw [Int.card_Icc]; omega
  intro i k hz
  have hu := (le_div_iff₀ hh).mp (Int.floor_le (z.2/h))
  have hl := (div_lt_iff₀ hh).mp (Int.lt_floor_add_one (z.2/h))
  have h₁ : (n:ℝ)-2 ≤ k := by
    apply le_of_mul_le_mul_right _ hh
    unfold n
    linarith [hz.2.2]
  have h₂ : (k:ℝ) ≤ n+2 := by
    apply le_of_mul_le_mul_right _ hh
    unfold n
    linarith [hz.2.1]
  rw [Finset.mem_Icc]
  exact ⟨by exact_mod_cast h₁,by exact_mod_cast h₂⟩

end DensityWindow

end
end LSV.Calibration.CIR
