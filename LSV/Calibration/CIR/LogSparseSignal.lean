/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.LogSparsePower

/-!
# The active scale estimate for nonconsecutive mollifications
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

variable {Q E G : ℝ × ℝ → ℝ} {I : Set ℝ} {τ : Measure ℝ} {z : ℝ × ℝ}

theorem Flow.sparse_signal (A : Flow I N Q G E) (hn : N ≠ 0)
    (hl : l ∈ Ioc (0:ℝ) 1) (hc : 16 ≤ C) (k : ℕ) :
    SparseSignal k (slab I) (Flow.levels N Q l) (Model.control N Q E l C) l := by
  intro z hz n ha
  have hr := radius_pos n
  have hp := hl.1
  let L := Model.size N Q E (scale l (k*n)) z
  have W := A.scale_data hn (scale_pos hp (k*n)) hz
  have hm : 0 < L := W.size
  have hb : threshold l n/2 ≤ 8*scale l (k*n)*L := by
    rcases le_total (8*scale l (k*n)*L) 1 with h|h
    · have he : scale l (k*(n+1)) ≤ scale l (k*n) := by
        rw [sparse_scale,sparse_scale,radius_next]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) (by linarith) _) hp.le
      exact ha.trans (W.log_diff (A.score_line hz) (fun y => hx (A.point (z := (z.1,y)) hz))
        (fun y => A.score_cost (z.1,y) hz) ⟨scale_pos hp _,he⟩ ⟨scale_pos hp _,le_rfl⟩ h)
    apply le_trans _ h
    unfold threshold
    linarith [mul_le_of_le_one_left hr.le hl.2,radius_le n]
  rw [threshold,sparse_scale] at hb
  change radius n ≤ radius n^(4*k)*(C*L)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc hm.le)
    (by positivity))
  apply le_of_mul_le_mul_left _ hp
  linarith only [hb]

def sparseLog (k N : ℕ) (Q : ℝ × ℝ → ℝ) (l : ℝ) :=
  blend l (sparse k (Flow.levels N Q l))

theorem sparse_inputs (hn : N ≠ 0) (hk : 0 ≤ K) :
    ∃ B ≥ (0:ℝ), ∀ {I : Set ℝ} {Q G E : ℝ × ℝ → ℝ} {τ : Measure ℝ} [SFinite τ]
      {l : ℝ}, Flow I N Q G E → (∀ᵐ t ∂τ, t ∈ I) → Budget (plane τ) E K →
      l ∈ Ioc (0:ℝ) 1 → ∃ D,
      Levels (slab I) (Flow.target Q) (Flow.levels N Q l) D l ∧
      Moments (law τ Q) N B D ∧
      ∀ k, SparseSignal k (slab I) (Flow.levels N Q l) D l := by
  obtain ⟨C,hC,hc⟩ := kernel_deriv N
  let A := max 16 (2*C)
  have ha : 16 ≤ A := le_max_left _ _
  have hb : 0 < A := by linarith
  refine ⟨A^N*(5*K),by positivity,?_⟩
  intro I Q G E τ _ l H hτ hi hl
  refine ⟨_,H.build hn hl ha ?_,H.moments hτ hn hi hk (by linarith) hl,
    H.sparse_signal hn hl ha⟩
  intro r hr y
  exact (hc r hr y).trans (mul_le_mul_of_nonneg_right
    (by linarith [show 2*C ≤ A from le_max_right _ _]) (pow_nonneg (base_range _ _).1 _))

end LogApprox
end
end LSV.Calibration.CIR
