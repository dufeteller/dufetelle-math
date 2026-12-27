/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.Threshold

/-!
# Existence and uniqueness of the conditional log partition
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

namespace Slice
variable (S : Slice) {ψ ξ : ℝ}

theorem positive_integral {f : ℝ → ℝ} (hf : Integrable f ray) (hp : ∀ y > 0, 0 < f y) :
    0 < ∫ y, f y ∂ray := by
  apply (integral_pos_iff_support_of_nonneg_ae ((ae_restrict_mem measurableSet_Ioi).mono
    fun _ hy => (hp _ hy).le) hf).mpr
  rw [Measure.restrict_apply' measurableSet_Ioi]
  refine lt_of_lt_of_le (isOpen_Ioi.measure_pos volume (show (Ioi (0:ℝ)).Nonempty from nonempty_Ioi)) (measure_mono ?_)
  exact fun y hy => ⟨(hp y hy).ne',hy⟩

theorem mass_pos (hψ : ψ ∈ S.domain) : 0 < S.mass ψ :=
  positive_integral (S.kernel_integrable hψ) fun _ hy => S.kernel_pos ψ hy

theorem domain_mono (hψ : ψ ∈ S.domain) (he : ψ ≤ ξ) : ξ ∈ S.domain :=
  fun hw => (hψ hw).trans_le he

theorem antitone {y : ℝ} (hy : 0 < y) : StrictAnti (fun p => S.kernel p y) := by
  intro a b hab
  exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left (exp_lt_exp.mpr
    (div_lt_div_of_pos_right (sub_lt_sub_left hab _) (mul_pos S.thermal (S.mode.bounds hy).1)))
    (rpow_pos_of_pos hy _)) (S.mode.bounds hy).1

theorem strict : StrictAntiOn S.mass S.domain := by
  intro a ha b hb hab
  have h := positive_integral ((S.kernel_integrable ha).sub (S.kernel_integrable hb))
    (fun y hy => sub_pos.mpr (S.antitone hy hab))
  rw [integral_sub' (S.kernel_integrable ha) (S.kernel_integrable hb)] at h
  exact sub_pos.mp h

theorem continuous_mass (hψ : ψ ∈ S.domain) : ContinuousAt S.mass ψ := by
  obtain ⟨ξ,hξ,hξ'⟩ : ∃ ξ ∈ S.domain, ξ < ψ := by
    by_cases hw : S.mode = .weighted
    · obtain ⟨ξ,h₁,h₂⟩ := exists_between (hψ hw)
      exact ⟨ξ,fun _ => h₁,h₂⟩
    exact ⟨ψ-1,fun h => (hw h).elim,by linarith⟩
  apply tendsto_integral_filter_of_dominated_convergence (S.kernel ξ)
    (Eventually.of_forall fun _ => (S.kernel_measurable _).aestronglyMeasurable) _
    (S.kernel_integrable hξ) (ae_of_all _ fun y => (S.continuous_kernel y).continuousAt)
  filter_upwards [lt_mem_nhds hξ'] with z hz
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  rw [Real.norm_of_nonneg (S.kernel_pos _ hy).le]
  exact (S.antitone hy hz).le

theorem mass_limit (hψ : ψ ∈ S.domain) : Tendsto S.mass atTop (𝓝 0) := by
  have ht : Tendsto S.mass atTop (𝓝 (∫ _ : ℝ, (0:ℝ) ∂ray)) := by
    refine tendsto_integral_filter_of_dominated_convergence (S.kernel ψ)
      (Eventually.of_forall fun _ => (S.kernel_measurable _).aestronglyMeasurable) ?_
      (S.kernel_integrable hψ) ?_
    · filter_upwards [eventually_gt_atTop ψ] with z hz
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      rw [Real.norm_of_nonneg (S.kernel_pos _ hy).le]
      exact (S.antitone hy hz).le
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hu : Tendsto (fun z => S.F y - z) atTop atBot := by
      refine tendsto_atBot.2 (fun b => ?_)
      filter_upwards [eventually_ge_atTop (S.F y-b)] with x hx
      linarith
    have he := (Real.tendsto_exp_atBot.comp
      (hu.atBot_div_const (mul_pos S.thermal (S.mode.bounds hy).1))).const_mul (y^(S.ν-1))
    have hh := he.const_mul (S.mode.w y)
    rw [mul_zero,mul_zero] at hh
    exact hh
  simpa only [MeasureTheory.integral_zero] using ht

theorem plain_root (hw : S.mode = .plain) :
    ∃ ψ ∈ S.domain, S.mass ψ = 1 := by
  have hd : (0:ℝ) ∈ S.domain := fun h => by simp [hw] at h
  have h := S.mass_pos hd
  refine ⟨S.τ * log (S.mass 0),fun h => by simp [hw] at h,?_⟩
  calc
    _ = ∫ y, S.kernel 0 y / S.mass 0 ∂ray := by
      apply integral_congr_ae
      refine ae_of_all _ fun y => ?_
      have ht := S.thermal
      have hh : S.exponent (S.τ*log (S.mass 0)) y = S.exponent 0 y - log (S.mass 0) := by
        simp only [exponent,hw,Mode.w,mul_one,sub_zero]
        field_simp
      simp only [kernel,raw,hh,exp_sub,exp_log h]
      ring
    _ = _ := by rw [integral_div]; exact div_self h.ne'

theorem root : ∃! ψ, ψ ∈ S.domain ∧ S.mass ψ = 1 := by
  have hh : ∃ ψ ∈ S.domain, S.mass ψ = 1 := by
    cases hw : S.mode with
    | plain => exact S.plain_root hw
    | weighted =>
      obtain ⟨a,ha,ha'⟩ := S.weighted_low hw
      obtain ⟨b,hb,hb'⟩ := ((eventually_gt_atTop a).and
        ((S.mass_limit ha).eventually (gt_mem_nhds one_pos))).exists
      have hc : ContinuousOn S.mass (Icc a b) := fun _ h =>
        (S.continuous_mass (S.domain_mono ha h.1)).continuousWithinAt
      obtain ⟨ψ,hψ,h⟩ := intermediate_value_Icc' hb.le hc ⟨le_of_lt hb',ha'.le⟩
      exact ⟨ψ,S.domain_mono ha hψ.1,h⟩
  obtain ⟨ψ,hψ,he⟩ := hh
  exact ⟨ψ,⟨hψ,he⟩,fun _ hx => S.strict.injOn hx.1 hψ (hx.2.trans he.symm)⟩

end Slice

end
end LSV.Calibration.CIR
