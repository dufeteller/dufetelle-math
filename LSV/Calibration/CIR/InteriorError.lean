/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.InteriorRatio

/-!
# Convergence of the local time score under the original price law
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5.Parabolic (Field)
open CIR.Dynamic (Budget)
open Sequence.Limit (WeakSolution)
open LSV.Interval (Cylinder Model)
namespace Quadratic.Construction
variable {D : Market} {P : Parameters} {μ : ProbabilityMeasure (ℝ × ℝ)} {m : ℕ}
  (U : Construction D P μ m) {z : ℝ × ℝ} {K p : ℝ}

open LSV.Interval (SectionDerivative)
open Sequence.Limit (expense)

open Flux (radius radius_pos radius_le radius_limit)
open SmoothCut (θ C window)
variable (n : ℕ)

open Chain (area line spanTime row)
variable {c d : ℝ}

open scoped ContDiff
open Chain (Pulse Witness component tested)
variable (i : ℕ) {j : ℕ} {ψ η χ : Field} {L : ℝ}

open LogApprox (slab time price current ht hx)
variable {b e : Field} {l : ℝ}

open InteriorFlow
variable {f g : Field}

variable {N k : ℕ} {r : ℝ}

open LogApprox (clock)

variable (A : Gate.Room D.T j c d) {ε : ℝ} {Q : Field}


def rateLoss (j : ℕ) (Q : Field) (z : ℝ × ℝ) :=
  |Gate.keep D.T j z*(rate Q z-U.β z)|

theorem loss_meas (j : ℕ) (hq : Measurable Q) : Measurable (U.rateLoss j Q) :=
  ((Gate.keep_meas D.T j).mul ((rate_meas Q hq).sub U.score.measurable)).norm

include A in
theorem loss_bound (hk : 1/((k:ℝ)+1) ≤ c) (hε : 0 ≤ ε)
    (h : U.Close j (U.smoothQ c d k) ε) :
    Budget U.law (U.rateLoss j (U.smoothQ c d k))
      ((2*D.T^m)*(∫ z, |lsvMollify k (U.tClip c d) z-U.tClip c d z|)+
        ε*(∫ z, |U.β z| ∂U.law)) := by
  have H := room_interior A
  have hi := U.tClip_int H
  let f (z : ℝ × ℝ) := |lsvMollify k (U.tClip c d) z-U.tClip c d z|
  have hf : Integrable f := ((lsvMollify_integrable _ _ hi).sub hi).abs
  have hp := D.pos
  have hb : Budget (Fisher.plane D.T) f (∫ z, f z) :=
    ⟨hf.mono_measure (plane_le _),integral_mono_measure (plane_le _) (ae_of_all _ fun _ =>
      abs_nonneg _) hf⟩
  have hg := U.paid_plane (fun z => |U.β z|)
  have hh : Budget (Fisher.plane D.T) (fun z => z.1^m*(U.F.q.q z*|U.β z|))
      (∫ z, |U.β z| ∂U.law) := ⟨hg.1.mp U.beta_int.abs,hg.2.ge⟩
  have hu := (hb.scale (by positivity : 0 ≤ 2*D.T^m)).add (hh.scale hε)
  have he := U.paid_plane (U.rateLoss j (U.smoothQ c d k))
  have hm := U.loss_meas j (lsvMollify_smooth k _ (U.qClip_int H)).continuous.measurable
  suffices hh : ∀ᵐ z ∂Fisher.plane D.T, |z.1^m*(U.F.q.q z*U.rateLoss j (U.smoothQ c d k) z)| ≤
      2*D.T^m*f z+ε*(z.1^m*(U.F.q.q z*|U.β z|)) by
    obtain ⟨ha,hb'⟩ := hu.dominate
      ((measurable_fst.pow_const m).mul (U.F.q.measurable.mul hm)).aestronglyMeasurable hh
    exact ⟨he.1.mpr ha,he.2.le.trans ((le_abs_self _).trans hb')⟩
  filter_upwards [Fisher.dates D.T] with z hz
  have hq : 0 < U.F.q.q z := U.F.q.positive _ hz z.2
  have ht := hz.1
  have hv := pow_nonneg ht.le m
  have hf' : 0 ≤ f z := abs_nonneg _
  by_cases hw : Gate.keep D.T j z = 0
  · rw [rateLoss,hw,zero_mul,abs_zero,mul_zero,mul_zero,abs_zero]
    positivity
  have hr := U.rate_error A hk h hw
  dsimp only at hr
  rw [rateLoss,abs_mul,abs_mul,abs_of_nonneg hv,abs_of_pos hq,abs_abs,abs_mul,mul_left_comm (U.F.q.q z)]
  apply (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (by positivity)
    (show |Gate.keep D.T j z| ≤ 1 from Gate.keep_bound ..)) hv).trans
  rw [abs_mul,abs_of_pos hq] at hr
  apply (mul_le_mul_of_nonneg_left hr hv).trans
  rw [mul_add,mul_left_comm (z.1^m) ε,mul_left_comm (z.1^m) 2,mul_assoc 2]
  exact add_le_add (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht.le hz.2 _) hf') (by norm_num)) le_rfl
include A in
theorem loss_small (hl : 0 < l) :
    ∀ᶠ k : ℕ in atTop, Budget U.law (U.rateLoss j (U.smoothQ c d k)) l := by
  have H := room_interior A
  have hh : Tendsto (fun n : ℕ => 1/((n:ℝ)+1)*(∫ z, |U.β z| ∂U.law)) atTop (𝓝 0) := by
    simpa only [zero_mul] using tendsto_one_div_add_atTop_nhds_zero_nat.mul_const
      (∫ z, |U.β z| ∂U.law)
  obtain ⟨a,ha⟩ := (hh.eventually (gt_mem_nhds (half_pos hl))).exists
  have hp : 0 < 1/((a:ℝ)+1) := by positivity
  have ht := (lsvMollify_L1 _ (U.tClip_int H)).const_mul (2*D.T^m)
  rw [mul_zero] at ht
  filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds H.pos),
    U.relative_price A hp,ht.eventually (gt_mem_nhds (half_pos hl))] with k hk hb hv
  obtain ⟨hi,hu⟩ := U.loss_bound A hk.le hp.le hb
  exact ⟨hi,hu.trans (by linarith only [ha,hv])⟩

end Quadratic.Construction
end
end LSV.Calibration.CIR
