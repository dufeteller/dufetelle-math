/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.FluxPair

/-!
# Summing the flux pairings and cancelling the common reference integral
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open LSV.Interval (SectionDerivative PriceDensity)
namespace Flux
variable {p s ε H : ℝ} {μ : Measure ℝ} {J U V : ℝ → ℝ} {n j : ℕ}

variable {ι : Type} [Fintype ι] (A : Stage ι) (t : Ioi (0:ℝ)) (v : ι → ℝ) (B : Barrier A.P A.U)


def width (p s : ℝ) := fee p s 0 + 2*(∑' n, fee p s n)
def price (p ε : ℝ) := |2*ε/ε^p| + |1/ε|

theorem width_pos (p s : ℝ) : 0 < width p s :=
  add_pos_of_pos_of_nonneg (fee_pos _ _ _) (mul_nonneg zero_le_two
    (tsum_nonneg fun n => (fee_pos p s n).le))

theorem price_nonneg (p ε : ℝ) : 0 ≤ price p ε :=
  add_nonneg (abs_nonneg _) (abs_nonneg _)

theorem telescope {f g C : ℕ → ℝ} {a b M L : ℝ} (hs : 1/2+1/p < s)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : ∀ n, 0 ≤ C n)
    (hC : Summable (fun n => fee p s n * C n))
    (h₀ : |f 0| ≤ fee p s 0 * (a + b*M))
    (he : ∀ n j, j = n ∨ j = n+1 → |f j + g n| ≤ fee p s n * (a+b*C n))
    (hl : Tendsto f atTop (𝓝 L)) :
    |L| ≤ width p s * a + b * (fee p s 0 * M + 2*∑' n, fee p s n*C n) := by
  apply le_of_tendsto hl.abs
  filter_upwards with N
  have hh (n : ℕ) : |f (n+1)-f n| ≤ 2*(fee p s n * (a+b*C n)) := by
    rw [← add_sub_add_right_eq_sub (f (n+1)) (f n) (g n),two_mul]
    exact (abs_sub _ _).trans (add_le_add (he n _ (Or.inr rfl)) (he n _ (Or.inl rfl)))
  have ht := ((fees hs).mul_right a).add (hC.mul_left b)
  have hu := ht.sum_le_tsum (Finset.range N) fun n _ =>
    add_nonneg (mul_nonneg (fee_pos _ _ _).le ha)
      (mul_nonneg hb (mul_nonneg (fee_pos _ _ _).le (hc n)))
  rw [((fees hs).mul_right a).tsum_add (hC.mul_left b),tsum_mul_right,tsum_mul_left] at hu
  have hi : |f N-f 0| ≤ 2 * ∑ n ∈ Finset.range N, (fee p s n * a + b*(fee p s n * C n)) := by
    rw [← Finset.sum_range_sub f,Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n _ => ?_)
    exact (hh n).trans_eq (by ring)
  have hv := abs_add_le (f N-f 0) (f 0)
  rw [sub_add_cancel] at hv
  unfold width
  linarith only [hv,hi,h₀,hu]

def total (μ : Measure ℝ) := ∫ x, A.expense (t,v,x) B ∂μ

theorem Block.bound (b : Block p s n μ J U V) (hp : 2 < p) (hε : 0 < ε)
    (hw : A.U.mode = .plain) (hb : B.Polynomial) (hi : Integrable J μ)
    (he : Integrable (fun x => A.expense (t,v,x) B) μ) (hj : j = n ∨ j = n+1) :
    |sample A t v μ J j + reference A t v μ V| ≤ fee p s n *
      (ε*(2*Truncation.cap A.P.ν+5)*total A t v B μ + price p ε * amount p s n μ J U V) := by
  obtain ⟨hl,hu⟩ := charge_integral he b (Truncation.cap A.P.ν) ε
  rw [b.test A t v hw hi j,← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hl.const_mul (fee p s n)) ?_).trans ?_
  · filter_upwards with x
    exact pair_bound A t v B hw hb hp hε hj s J U V x
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hu (fee_pos p s n).le

end Flux

end
end LSV.Calibration.CIR
