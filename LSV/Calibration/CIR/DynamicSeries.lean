/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.DynamicCost

/-!
# Summation of the signed layer pairings with no bound on the number of bins
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

namespace Dynamic
open Flux (radius radius_pos radius_le)
variable {p w ξ r B c N L K A η b ε : ℝ}

namespace Tuning
variable (S : Tuning p w ξ)


def mass := (∑' j, S.row j)*(∑' i, S.column i)

theorem mass_pos : 0 < S.mass :=
  mul_pos (S.weights.1.tsum_pos (fun j => (S.row_pos j).le) 0 (S.row_pos 0))
    (S.weights.2.tsum_pos (fun i => (S.column_pos i).le) 0 (S.column_pos 0))

/-- The signed pairing with a fixed layer is a finite sum. Its terms may
be estimated at any resolution. Only the signed partial sums are
required to converge to the pairing with the logarithm. -/
def Blocks (K N A : ℝ) : Prop :=
  ∃ (I : ℕ → Finset ℕ) (D : ℕ → ℕ → ℝ),
    Tendsto (fun n => ∑ j ∈ Finset.range n, ∑ i ∈ I j, D j i) atTop (𝓝 A) ∧
    ∀ j, ∀ i ∈ I j, ∀ l ∈ Ioc (0:ℝ) 1, |D j i| ≤
      K * (1+|log (radius j)|) * S.cost l N (radius j) (radius i)⁻¹

theorem series (hk : 0 < K) (hn : 1 ≤ N) (h : S.Blocks K N A) (hc : c ∈ Ioc (0:ℝ) 1) :
    |A| ≤ K * S.mass * S.fee c N := by
  obtain ⟨I,D,hlim,hd⟩ := h
  have hp := one_pos.trans_le hn
  have hf := S.fee_pos hc.1 hp
  let L := K*S.fee c N
  have hl : 0 < L := mul_pos hk hf
  have h₁ (j : ℕ) (i : ℕ) (hi : i ∈ I j) : |D j i| ≤ L*S.row j*S.column i := by
    have hr : radius j ∈ Ioc (0:ℝ) 1 := ⟨radius_pos j,radius_le j⟩
    have hb := (one_le_inv₀ (radius_pos i)).mpr (radius_le i)
    apply (hd j i hi _ (S.admissible hc hr hb)).trans
    apply (mul_le_mul_of_nonneg_left (S.cost_upper hc.1 hr hb hp) (by positivity)).trans
    rw [mul_assoc L,← S.weight_eq,weight]
    unfold L
    exact le_of_eq (by ring)
  have h₂ (j : ℕ) : |∑ i ∈ I j, D j i| ≤ L*S.row j*(∑' i, S.column i) := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply (Finset.sum_le_sum (h₁ j)).trans
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (S.weights.2.sum_le_tsum (I j)
      (fun i _ => (S.column_pos i).le)) (mul_pos hl (S.row_pos j)).le
  apply le_of_tendsto hlim.abs
  filter_upwards with n
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply (Finset.sum_le_sum fun j _ => h₂ j).trans
  rw [← Finset.sum_mul,← Finset.mul_sum]
  have he := S.weights.1.sum_le_tsum (Finset.range n) (fun j _ => (S.row_pos j).le)
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he hl.le)
    (tsum_nonneg (fun i => (S.column_pos i).le))).trans
  unfold L mass
  exact le_of_eq (by ring)

end Tuning

end Dynamic

end
end LSV.Calibration.CIR
