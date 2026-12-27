/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.LogSparseSignal

/-!
# Uniform logarithmic decomposition at a prescribed order P
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open scoped ContDiff
namespace LogApprox
open Flux (radius radius_pos radius_le radius_limit)
open CIR.Dynamic (Budget)
variable {x y l r a b P K C L Z : ℝ} {n N k : ℕ}

variable {μ : Measure (ℝ × ℝ)} {U : Set (ℝ × ℝ)} {F : ℝ × ℝ → ℝ}
  {H D : ℕ → ℝ × ℝ → ℝ} {z : ℝ × ℝ}

theorem sparse_split {ε : ℝ} (hP : 0 ≤ P) (hε : 0 ≤ ε) (hK : 0 ≤ K) (hk : 0 < k) :
    ∃ B ≥ (2:ℝ), ∀ {μ : Measure (ℝ × ℝ)} {U : Set (ℝ × ℝ)}
      {F : ℝ × ℝ → ℝ} {H D : ℕ → ℝ × ℝ → ℝ} {l : ℝ} {N : ℕ},
      (∀ᵐ z ∂μ, z ∈ U) → l ∈ Ioc (0:ℝ) 1 → N ≠ 0 →
      ((2*k+2:ℕ):ℝ)*P ≤ ((k*N:ℕ):ℝ) →
      Levels U F H D l → Moments μ N K D → SparseSignal k U H D l →
      Resolved μ U P ε B l F (blend l (sparse k H)) := by
  obtain ⟨C,hc,hC⟩ := correction_bound
  let A := (2+2*sparseCost k*C)^P*(3*K)
  refine ⟨max 2 A,le_max_left _ _,?_⟩
  intro μ U F H D l N hu hl hn hp G W hs
  have hh : ∀ᵐ z ∂μ, l*|time (blend l (sparse k H)) z| ≤
      (1+2*sparseCost k*C)*root k N (sparse k D) z^(2*k+2) ∧
      |price (F-blend l (sparse k H)) z| ≤
      (2+2*sparseCost k*C)*root k N (sparse k D) z^(2*k+2) := by
    filter_upwards [hu] with z hz
    obtain ⟨M,hm⟩ := G.finite hz
    obtain ⟨h1,_,he⟩ := root_bound hk hn (D := sparse k D) (z := z) ⟨M,fun n => hm _⟩
    exact hs.derivatives G hk hz hl.1 hc hC h1 he
  have hL : 0 < l^(-1-ε) := Real.rpow_pos_of_pos hl.1 _
  have hx : l⁻¹ ≤ l^(-1-ε) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_ge hl.1 hl.2 (by linarith)
  have hc' : 0 ≤ 2+2*sparseCost k*C := by have := sparse_cost_pos k; positivity
  refine ⟨fun z hz => ⟨blend_smooth hl.1 (hs.local_bound G hk hz) (fun n => G.regular z hz _),
    hs.residual G hk hl.1 hz⟩,?_,?_⟩
  · have h := (W.sparse k).sparse_test hk hK hn hP hp hc' hL
      (f := time (blend l (sparse k H))) (meas_part _ _) (by
      filter_upwards [hh,hu] with z hz hu'
      apply (div_le_div_of_nonneg_left (abs_nonneg _) (inv_pos.mpr hl.1) hx).trans
      rw [div_inv_eq_mul,mul_comm]
      obtain ⟨M,hm⟩ := G.finite hu'
      have h1 := (root_bound hk hn (D := sparse k D) (z := z) ⟨M,fun n => hm _⟩).1
      exact hz.1.trans (mul_le_mul_of_nonneg_right (by linarith)
        (pow_nonneg (zero_le_one.trans h1) _)))
    exact ⟨h.integrable,h.upper.trans (le_max_right _ _)⟩
  have h := (W.sparse k).sparse_test hk hK hn hP hp hc' one_pos
    (f := price (F-blend l (sparse k H))) (meas_part _ _)
    (hh.mono fun z hz => by rw [div_one]; exact hz.2)
  exact ⟨h.integrable,h.upper.trans (le_max_right _ _)⟩

end LogApprox
end
end LSV.Calibration.CIR
