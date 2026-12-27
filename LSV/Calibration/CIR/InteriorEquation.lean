/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.InteriorCost

/-!
# A classical continuity equation for the regularized density and flux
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


theorem smooth_jensen (H : Interior D c d) (hk : 1/((k:ℝ)+1) ≤ c)
    (hz : z.1 ∈ Ioo (c+c) (d-c)) (hn : N ≠ 0) (h : Budget U.law (U.toll N) K)
    (hf : Measurable f) (hw : ∀ z, |f z|^N ≤ U.toll N z) :
    U.smoothQ c d k z * (|lsvMollify k (U.clip c d f) z|/U.smoothQ c d k z)^N ≤
      U.smoothToll c d N k z := by
  apply InteriorFlow.jensen (U.qClip_int H) (U.clip_int H hf (U.toll_int hn h hf hw))
    (U.clip_int H (U.toll_meas N) h.integrable) (U.smooth_pos H hk hz) hn
  intro w
  refine ⟨U.clip_nonneg H (fun _ => zero_le_one) w,f w,?_⟩
  by_cases hu : w ∈ slab (Icc c d)
  · have hh := (U.clip_eq (z := w) H hu f).2
    simpa only [qClip,clip,indicator_of_mem hu,mul_one,true_and] using
      And.intro (rfl : U.F.q.q w*f w = _) (mul_le_mul_of_nonneg_left (hw w) hh.le)
  simp [qClip,clip,indicator_of_notMem hu]

theorem smooth_equation (H : Interior D c d) (hk : 1/((k:ℝ)+1) ≤ c)
    (hn : N ≠ 0) (h : Budget U.law (U.toll N) K) :
    LogApprox.Flow (Ioo (c+c) (d-c)) N (U.smoothQ c d k)
      (U.smoothG c d k) (U.smoothToll c d N k) := by
  have hq := lsvMollify_smooth k _ (U.qClip_int H)
  have he := lsvMollify_smooth k _ (U.clip_int H (U.toll_meas N) h.integrable)
  have hg := lsvMollify_smooth k _ (U.jClip_int H hn h)
  refine ⟨⟨isOpen_Ioo,hq.continuous.measurable,he.continuous.measurable,
    hq.continuous.continuousOn,he.continuous.continuousOn,fun _ hz => U.smooth_pos H hk hz,?_⟩,
    hq.contDiffOn,hg.continuous.continuousOn,?_,?_,?_⟩
  · intro z hz
    have hh := U.smooth_jensen H hk (z := z) hz hn h (f := fun _ => 1) measurable_const
      (fun z => by simpa using (U.toll_bounds N z).1)
    have hp := U.smooth_pos H hk (z := z) hz
    change U.smoothQ c d k z * (|U.smoothQ c d k z|/U.smoothQ c d k z)^N ≤ _ at hh
    rwa [abs_of_pos hp,div_self hp.ne',one_pow,mul_one] at hh
  · intro z hz
    have ht' := (U.clipped_time H).derivative (U.qClip_int H) (U.tClip_int H) hk (z := z) hz
    have hx' := (U.clipped_flux H).derivative (U.jClip_int H hn h) (U.tClip_int H) k z
    rw [smoothQ,ht',← hx']
    exact hx hg.contDiffAt
  · intro z hz
    rw [smoothQ,(U.clipped_price H).derivative (U.qClip_int H) (U.xClip_int H hn h)]
    exact U.smooth_jensen H hk hz hn h U.F.q.score_measurable (fun z => (U.toll_bounds N z).2.1)
  exact fun _ hz => U.smooth_jensen H hk hz hn h (U.J_meas.div_const 2)
    (fun z => (U.toll_bounds N z).2.2)
end Quadratic.Construction
end
end LSV.Calibration.CIR
