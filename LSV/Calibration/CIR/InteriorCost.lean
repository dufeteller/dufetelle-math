/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.InteriorClock

/-!
# Cost of the weighted convolution on shrinking interior strips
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


abbrev smoothToll (c d : ℝ) (N k : ℕ) := lsvMollify k (U.clip c d (U.toll N))
abbrev smoothQ (c d : ℝ) (k : ℕ) := lsvMollify k (U.qClip c d)
abbrev smoothG (c d : ℝ) (k : ℕ) := lsvMollify k (U.jClip c d)

theorem smooth_budget (H : Interior D c d) (h : Budget U.law (U.toll N) K)
    (hk : 1/((k:ℝ)+1) ≤ c) :
    Budget (LogApprox.plane ((clock D.T m).restrict (Ioo (c+c) (d-c))))
      (U.smoothToll c d N k) (2^m*K) := by
  have hw := U.weightedToll_budget H h
  have hi := U.clip_int H (U.toll_meas N) h.integrable
  have hv := U.clip_nonneg H (fun x => zero_le_one.trans (U.toll_bounds N x).1)
  have hc : Budget volume (lsvMollify k (U.weightedToll c d N)) K :=
    ⟨lsvMollify_integrable _ _ hw.integrable,(lsvMollify_mass _ _ hw.integrable).le.trans hw.upper⟩
  apply clock_budget (hc.scale (by positivity : 0 ≤ (2:ℝ)^m))
    (fun z => mul_nonneg (by positivity)
      (lsvMollify_nonneg _ _ (ae_of_all _ (U.weightedToll_nonneg H N)) z))
    (lsvMollify_smooth k _ hi).continuous.measurable measurableSet_Ioo
  intro z hz
  have hp := H.pos
  have ht := (add_pos hp hp).trans hz.1
  rw [abs_of_nonneg (mul_nonneg (pow_nonneg ht.le _)
    (lsvMollify_nonneg k _ (ae_of_all _ hv) z)),InteriorFlow.convolution,
    InteriorFlow.convolution,← integral_const_mul,← integral_const_mul]
  apply integral_mono ((conv_int k hi z).const_mul _) ((conv_int k hw.integrable z).const_mul _)
  intro w
  dsimp only
  by_cases hh : lsvKernel k (z-w) = 0
  · simp [hh]
  have ha := inside hh hk (show z.1 ∈ Ioo (c+c) (d-c) from hz)
  have hb := (norm_fst_le (z-w)).trans_lt ((near hh).trans_le hk)
  rw [Prod.fst_sub,Real.norm_eq_abs,abs_lt] at hb
  have hu := pow_le_pow_left₀ ht.le (show z.1 ≤ 2*w.1 by linarith [ha.1]) m
  rw [mul_pow] at hu
  exact (mul_le_mul_of_nonneg_right hu (mul_nonneg (lsvKernel_nonneg _ _) (hv w))).trans_eq
    (by unfold weightedToll; ring)

theorem smooth_pos (H : Interior D c d) (hk : 1/((k:ℝ)+1) ≤ c)
    (hz : z.1 ∈ Ioo (c+c) (d-c)) : 0 < U.smoothQ c d k z := by
  have hh : Integrable (fun w => lsvKernel k (z-w)) :=
    (lsvKernel_integrable k).comp_sub_left z
  have hp : (0:ℝ) < ∫ w, lsvKernel k (z-w) := by
    rw [integral_sub_left_eq_self,lsvKernel_mass]
    exact one_pos
  rw [integral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun _ => lsvKernel_nonneg _ _) hh] at hp
  rw [smoothQ,InteriorFlow.convolution,integral_pos_iff_support_of_nonneg_ae
    (ae_of_all _ fun w => mul_nonneg (lsvKernel_nonneg _ _)
      (U.clip_nonneg H (fun _ => zero_le_one) w)) (conv_int k (U.qClip_int H) z)]
  apply hp.trans_le
  apply measure_mono
  intro w hw
  obtain ⟨he,hq⟩ := U.clip_eq (z := w) H (Ioo_subset_Icc_self (inside hw hk hz)) (fun _ => 1)
  refine mul_ne_zero hw ?_
  change U.clip c d (fun _ => 1) w ≠ 0
  rw [he,mul_one]
  exact hq.ne'
end Quadratic.Construction
end
end LSV.Calibration.CIR
