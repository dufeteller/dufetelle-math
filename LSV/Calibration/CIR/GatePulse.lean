/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.DynamicIncrement

/-!
# Compact smooth tests yield bounded pulses for the homogeneous chain rule
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open scoped ContDiff
open V5.Parabolic (Field)
open LogApprox (slab time price ht hx)
open Flux (radius radius_pos radius_le radius_limit)
namespace Gate
variable {ψ e : Field} {T c d K x t r : ℝ} {m n : ℕ}


def Outside (ψ : Field) (K : ℝ) :=
  ∀ t x : ℝ, K < |x| → ψ (t,x) = 0

theorem support_bound (hc : HasCompactSupport ψ) :
    ∃ B, 0 < B ∧ Outside ψ B := by
  obtain ⟨B,hB⟩ := hc.exists_bound_of_continuousOn
    (continuous_snd.continuousOn : ContinuousOn (fun z : ℝ × ℝ => z.2) (tsupport ψ))
  refine ⟨max 1 B,zero_lt_one.trans_le (le_max_left ..),fun t x hx => ?_⟩
  apply image_eq_zero_of_notMem_tsupport
  exact fun h => (not_le_of_gt hx) ((hB (t,x) h).trans (le_max_right ..))

theorem cutoff (hs : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) :
    ∃ B : ℝ, ∀ {K L : ℝ}, B ≤ K → B ≤ L → Chain.Cutoff c d K L ψ := by
  obtain ⟨A,hA,hz⟩ := support_bound hc
  obtain ⟨M,hM⟩ := hc.exists_bound_of_continuous hs.continuous
  obtain ⟨C,hC⟩ := hs.lipschitzWith_of_hasCompactSupport hc (by simp)
  refine ⟨max A (max M C),?_⟩
  intro K L hk hl
  obtain ⟨ha,hb⟩ := max_le_iff.mp hl
  obtain ⟨hm,hc'⟩ := max_le_iff.mp hb
  refine ⟨hA.trans_le ha,hs.continuous.measurable,
    fun t _ x hx => hz t x (((max_le_iff.mp hk).1).trans_lt hx),
    fun t _ x => (hM (t,x)).trans hm,?_⟩
  intro t _ x y
  have he := hC.dist_le_mul (t,y) (t,x)
  rw [Prod.dist_eq,dist_self,max_eq_right dist_nonneg,Real.dist_eq,Real.dist_eq,abs_sub_comm y x] at he
  exact he.trans (mul_le_mul_of_nonneg_right hc' (abs_nonneg _))

theorem pulse (hs : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    (hl : ∀ x, ψ (c,x) = 0) (hr : ∀ x, ψ (d,x) = 0) :
    ∃ K L, Chain.Pulse c d K L ψ (time ψ) (price ψ) := by
  have hh : ContDiff ℝ ∞ (time ψ) := (hs.fderiv_right (by simp)).clm_apply contDiff_const
  have hg : ContDiff ℝ ∞ (price ψ) := (hs.fderiv_right (by simp)).clm_apply contDiff_const
  have hk : HasCompactSupport (price ψ) := hc.fderiv_apply ℝ _
  obtain ⟨A,hA⟩ := cutoff (c := c) (d := d) hs hc
  obtain ⟨B,hB⟩ := cutoff (c := c) (d := d) hh (hc.fderiv_apply ℝ _)
  obtain ⟨C,hC⟩ := cutoff (c := c) (d := d) hg hk
  let L := max A (max B C)
  have h₁ : A ≤ L := le_max_left ..
  have h₂ : B ≤ L := (le_max_left ..).trans (le_max_right ..)
  have h₃ : C ≤ L := (le_max_right ..).trans (le_max_right ..)
  have hu := hC h₃ h₃
  refine ⟨L,L,hu.pos,hA h₁ h₁,hB h₂ h₂,?_,fun t _ x =>
    hx (hs.contDiffAt (x := (t,x))),hu.meas,hu.bdd,hu.zero⟩
  apply ae_of_all
  intro y
  have hv : ContDiff ℝ 1 (fun t => ψ (t,y)) :=
    (hs.comp (contDiff_id.prodMk (contDiff_const (c := y)))).of_le (by simp)
  exact ⟨hv.contDiffOn.absolutelyContinuousOnInterval,
    ae_of_all _ fun t => ht (hs.contDiffAt (x := (t,y))),hl y,hr y⟩


end Gate

end
end LSV.Calibration.CIR
