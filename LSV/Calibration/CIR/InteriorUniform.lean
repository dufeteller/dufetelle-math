/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.InteriorEquation

/-!
# Uniform convergence of the convolved density on interior price boxes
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


theorem price_uniform (H : Interior D c d) (R : ℝ) (hl : 0 < l) :
    ∀ᶠ k : ℕ in atTop, ∀ z : ℝ × ℝ, z.1 ∈ Ioo (c+c) (d-c) → |z.2| ≤ R →
      |U.smoothQ c d k z - U.F.q.q z| ≤ l := by
  let S := Icc c d ×ˢ Icc (-(R+1)) (R+1)
  have hc : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have hh : ContinuousOn U.F.q.q S :=
    ((D.target P).joint U.F.equation U.F.q).mono fun _ hz =>
      ⟨⟨H.pos.trans_le hz.1.1,hz.1.2.trans H.le⟩,mem_univ _⟩
  obtain ⟨δ,hδ,hu⟩ := Metric.uniformContinuousOn_iff.mp
    (hc.uniformContinuousOn_of_continuous hh) l hl
  have hp := H.pos
  filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually
    (gt_mem_nhds (lt_min hp (lt_min hδ one_pos)))] with k hk
  intro z hz hR
  obtain ⟨h₁,h₂,h₃⟩ := (show 1/((k:ℝ)+1) < c ∧ 1/((k:ℝ)+1) < δ ∧ 1/((k:ℝ)+1) < 1 from
    by simpa only [lt_min_iff] using hk)
  have hi := (lsvKernel_integrable k).comp_sub_left z
  have hm : (∫ w, lsvKernel k (z-w)) = 1 := (integral_sub_left_eq_self _ volume z).trans (lsvKernel_mass k)
  have he : (∫ w, lsvKernel k (z-w)*U.F.q.q z) = U.F.q.q z := by
    rw [integral_mul_const,hm,one_mul]
  have hb : (∫ w, lsvKernel k (z-w)*l) = l := by rw [integral_mul_const,hm,one_mul]
  rw [smoothQ,InteriorFlow.convolution,← he,← integral_sub (conv_int k (U.qClip_int H) z)
    (hi.mul_const _),← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hi.mul_const l) ?_).trans_eq hb
  refine ae_of_all _ fun w => ?_
  by_cases hw : lsvKernel k (z-w) = 0
  · simp [hw]
  have ha := inside hw h₁.le hz
  have hx := (norm_snd_le (z-w)).trans_lt ((near hw).trans h₃)
  rw [Prod.snd_sub,Real.norm_eq_abs,abs_lt] at hx
  have hz' : z ∈ S := ⟨⟨by linarith [hz.1],by linarith [hz.2]⟩,
    abs_le.mp (by linarith)⟩
  have hw' : w ∈ S := ⟨Ioo_subset_Icc_self ha,
    ⟨by linarith [(abs_le.mp hR).1],by linarith [(abs_le.mp hR).2]⟩⟩
  have hq := hu z hz' w hw' (by rw [dist_eq_norm]; exact (near hw).trans h₂)
  rw [dist_comm,dist_eq_norm] at hq
  have hwq : U.qClip c d w = U.F.q.q w :=
    ((U.clip_eq (z := w) H (Ioo_subset_Icc_self ha) (fun _ => 1)).1).trans (mul_one _)
  rw [hwq,← mul_sub,norm_mul,Real.norm_of_nonneg (lsvKernel_nonneg _ _)]
  exact mul_le_mul_of_nonneg_left hq.le (lsvKernel_nonneg _ _)
end Quadratic.Construction
end
end LSV.Calibration.CIR
