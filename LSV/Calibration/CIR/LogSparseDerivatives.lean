/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.LogSparseLevels

/-!
# Spatial and time estimates with growth exponent 2 + 2/k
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

theorem SparseSignal.derivatives (hs : SparseSignal k U H D l) (G : Levels U F H D l)
    (hk : 0 < k) (hz : z ∈ U) (hl : 0 < l) (hc : 1 ≤ C)
    (hC : ∀ r > (0:ℝ), ∀ x, |deriv (correct r) x| ≤ C)
    (hZ : 1 ≤ Z) (hd : ∀ n, radius n * D (k*n) z ≤ Z^k) :
    l*|time (blend l (sparse k H)) z| ≤ (1+2*sparseCost k*C)*Z^(2*k+2) ∧
    |price (F-blend l (sparse k H)) z| ≤ (2+2*sparseCost k*C)*Z^(2*k+2) := by
  have hr := hs.local_bound G hk hz
  have hg (n : ℕ) : ContDiffAt ℝ ∞ (sparse k H n) z := G.regular z hz _
  have hh := blend_smooth hl hr hg
  constructor
  · rw [← (ht hh).deriv]
    apply sparse_rate (γ := fun t => (t,z.2)) (H := sparse k H) (by fun_prop)
      hk hl hl hZ hc hC hr ⟨hs.active_bound hz hd,?_⟩ (fun n => ht (hg n))
    intro n
    refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left
      (G.clock z hz (k*n)) (radius_pos n).le).trans (hd n))
    rw [sparse_scale,pow_succ]
    unfold sparse
    ring
  have hp : |price (blend l (sparse k H)) z| ≤ (1+2*sparseCost k*C)*Z^(2*k+2) := by
    rw [← (hx hh).deriv,← one_mul |deriv _ _|]
    apply sparse_rate (γ := fun x => (z.1,x)) (H := sparse k H) (by fun_prop)
      hk hl one_pos hZ hc hC hr ⟨hs.active_bound hz hd,?_⟩ (fun n => hx (hg n))
    intro n
    rw [one_mul]
    have hu : radius n^(4*k+1) ≤ radius n := by
      simpa using pow_le_pow_of_le_one (radius_pos n).le (radius_le n)
        (by omega : 1 ≤ 4*k+1)
    exact (mul_le_mul hu (G.space z hz (k*n)) (abs_nonneg _) (radius_pos _).le).trans (hd _)
  have he : price (F-blend l (sparse k H)) z = price F z-price (blend l (sparse k H)) z := by
    unfold price
    rw [fderiv_sub ((G.smooth z hz).differentiableAt (by simp)) (hh.differentiableAt (by simp))]
    rfl
  have hu : D 0 z ≤ Z^k := by simpa [radius] using hd 0
  rw [he]
  apply (abs_sub _ _).trans
  linarith only [hp,G.score z hz,hu,pow_le_pow_right₀ hZ (by omega : k ≤ 2*k+2)]

end LogApprox
end
end LSV.Calibration.CIR
