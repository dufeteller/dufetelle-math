/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.LogSparseRate

/-!
# Density-dependent bounds on the selected subfamily of averages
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

def SparseSignal (k : ℕ) (U : Set (ℝ × ℝ)) (H D : ℕ → ℝ × ℝ → ℝ) (l : ℝ) :=
  ∀ z ∈ U, ∀ n, active l (sparse k H) n z → radius n ≤ radius n^(4*k)*D (k*n) z

theorem Moments.sparse (h : Moments μ N K D) (k : ℕ) :
    Moments μ N K (LogApprox.sparse k D) :=
  ⟨h.mass,fun n => h.bound _,h.finite.mono fun z hz => by
    obtain ⟨M,hm⟩ := hz
    exact ⟨M,fun n => hm _⟩⟩

namespace SparseSignal
variable (hs : SparseSignal k U H D l) (G : Levels U F H D l)

include hs in
theorem active_bound (hz : z ∈ U) (hd : ∀ i, radius i*D (k*i) z ≤ Z^k) (n : ℕ)
    (ha : active l (sparse k H) n z) : radius n^2 ≤ radius n^(4*k)*Z^k := by
  have hr := radius_pos n
  rw [sq]
  exact (mul_le_mul_of_nonneg_left (hs z hz n ha) hr.le |>.trans_eq
    (by ring : radius n * (radius n^(4*k) * D (k*n) z) =
      radius n^(4*k)*(radius n * D (k*n) z))).trans
      (mul_le_mul_of_nonneg_left (hd n) (by positivity))

include G hs in
theorem local_bound (hk : 0 < k) (hz : z ∈ U) : Local l (sparse k H) z := by
  obtain ⟨M,hm⟩ := G.bounded z hz
  refine ⟨M,hm.mono fun w hw n hn => ?_⟩
  have hr := radius_pos n
  apply le_of_mul_le_mul_left _ hr
  rw [mul_one,← mul_assoc,← pow_succ']
  exact (hs w hw.1 n hn).trans (mul_le_mul
    (pow_le_pow_of_le_one hr.le (radius_le n) (by omega)) (hw.2 _).2 (hw.2 _).1 (by positivity))

include G hs in
theorem residual (hk : 0 < k) (hl : 0 < l) (hz : z ∈ U) :
    |F z-blend l (sparse k H) z| ≤ 2*l := by
  have ht : Tendsto (fun n : ℕ => k*n) atTop atTop :=
    tendsto_atTop_mono (f := id) (fun n => Nat.le_mul_of_pos_left n hk) tendsto_id
  obtain ⟨M,hm⟩ := hs.local_bound G hk hz
  exact blend_error hl hm.self_of_nhds ((G.limit z hz).comp ht)

end SparseSignal

end LogApprox
end
end LSV.Calibration.CIR
