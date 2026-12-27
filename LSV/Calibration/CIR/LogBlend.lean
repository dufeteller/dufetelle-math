/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.LogCorrection

/-!
# Uniform remainder and local finiteness of the retained logarithmic corrections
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
variable {x y l r a b P K C L Z : ℝ} {n N : ℕ}

variable {Ω : Type} {H : ℕ → Ω → ℝ} {z : Ω}


def step (l : ℝ) (H : ℕ → Ω → ℝ) (n : ℕ) (z : Ω) :=
  correct (threshold l n) (H (n+1) z-H n z)
def blend (l : ℝ) (H : ℕ → Ω → ℝ) (z : Ω) :=
  H 0 z+∑' n, step l H n z

theorem error_sum (hl : 0 < l) (H : ℕ → Ω → ℝ) (z : Ω) (n : ℕ) :
    |H n z-(H 0 z+∑ i ∈ Finset.range n, step l H i z)| ≤ 2*l := by
  have he : H n z-(H 0 z+∑ i ∈ Finset.range n, step l H i z) =
      ∑ i ∈ Finset.range n, ((H (i+1) z-H i z) - step l H i z) := by
    rw [Finset.sum_sub_distrib,Finset.sum_range_sub (fun i => H i z)]
    ring
  rw [he]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ i ∈ Finset.range n, l*radius i :=
      Finset.sum_le_sum fun i _ => correct_error (threshold_pos hl _) _
    _ ≤ 2*l := by rw [← Finset.mul_sum,mul_comm]; gcongr; exact radius_bound _

def active (l : ℝ) (H : ℕ → Ω → ℝ) (n : ℕ) (z : Ω) :=
  threshold l n/2 ≤ |H (n+1) z-H n z|

/-- A common local bound on the rescaled large-increment events. -/
def rare (l : ℝ) (H : ℕ → Ω → ℝ) (z : Ω) (Z : ℝ) :=
  ∀ n : ℕ, active l H n z → 1 ≤ radius n^2*Z

theorem truncate (hl : 0 < l) (Z : ℝ) :
    ∃ n : ℕ, ∀ m ≥ n, ∀ z, rare l H z Z →
      blend l H z = H 0 z + ∑ i ∈ Finset.range m, step l H i z := by
  have ht : Tendsto (fun n => radius n^2*Z) atTop (𝓝 0) := by
    simpa using (radius_limit.pow 2).mul_const Z
  obtain ⟨n,hn⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds zero_lt_one))
  refine ⟨n,fun m hm z hz => congrArg (H 0 z+·) (tsum_eq_sum fun i hi => ?_)⟩
  have hw : ¬active l H i z := fun h =>
    (hn i (hm.trans (le_of_not_gt (mt Finset.mem_range.mpr hi)))).not_ge (hz _ h)
  exact correct_out (threshold_pos hl _) (le_of_not_ge hw)

theorem blend_error (hl : 0 < l) (hr : rare l H z Z)
    (ht : Tendsto (fun n => H n z) atTop (𝓝 x)) :
    |x-blend l H z| ≤ 2*l := by
  obtain ⟨n,hn⟩ := truncate (H := H) hl Z
  apply le_of_tendsto ((ht.sub_const (blend l H z)).abs)
  filter_upwards [eventually_ge_atTop n] with m hm
  rw [hn m hm z hr]
  exact error_sum hl _ _ _

def Local [TopologicalSpace Ω] (l : ℝ) (H : ℕ → Ω → ℝ) (z : Ω) :=
  ∃ Z : ℝ, ∀ᶠ w in 𝓝 z, rare l H w Z

theorem local_sum [TopologicalSpace Ω] (hl : 0 < l) (hr : Local l H z) :
    ∃ n : ℕ, blend l H =ᶠ[𝓝 z] fun w => H 0 w+∑ i ∈ Finset.range n, step l H i w := by
  obtain ⟨Z,hZ⟩ := hr
  obtain ⟨n,hn⟩ := truncate (H := H) hl Z
  exact ⟨n,hZ.mono fun w hw => hn n le_rfl w hw⟩

theorem blend_smooth {F : ℕ → ℝ × ℝ → ℝ} {w : ℝ × ℝ} (hl : 0 < l)
    (hr : Local l F w) (hf : ∀ n, ContDiffAt ℝ ∞ (F n) w) :
    ContDiffAt ℝ ∞ (blend l F) w := by
  obtain ⟨n,hn⟩ := local_sum hl hr
  apply ContDiffAt.congr_of_eventuallyEq _ hn
  apply (hf 0).add
  apply ContDiffAt.sum
  exact fun i _ => (correct_smooth _).contDiffAt.comp w ((hf _).sub (hf _))

end LogApprox
end
end LSV.Calibration.CIR
