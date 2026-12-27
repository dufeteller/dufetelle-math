/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.Stage

/-!
# Local lower estimates for the partition, uniform down to zero temperature
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

theorem Mode.interval_floor (mode : Mode) (ν : ℝ) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : Slice), S.mode = mode → S.ν = ν →
      ∀ D : ℝ, (∀ y ∈ Ioo a b, D ≤ S.F y) → D-S.τ*C ≤ S.psi := by
  let g (y : ℝ) := mode.w y * y^(ν-1)
  have hc : ContinuousOn g (Icc a b) := by
    have hp : ∀ y ∈ Icc a b, 0 < y := fun _ h => ha.trans_le h.1
    unfold g
    apply ContinuousOn.mul
    · cases mode
      · exact continuousOn_id.div (continuousOn_const.add continuousOn_id)
          (fun y hy => (add_pos one_pos (hp _ hy)).ne')
      exact continuousOn_const
    exact continuousOn_id.rpow_const (fun y hy => Or.inl (hp y hy).ne')
  obtain ⟨r,hr,hg⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab.le) hc
  have hp := ha.trans_le hr.1
  have hgr : 0 < g r := mul_pos (mode.bounds hp).1 (rpow_pos_of_pos hp _)
  have hba := sub_pos.mpr hab
  refine ⟨|log ((b-a)*g r)|,abs_nonneg _,fun S hw hn D hd => ?_⟩
  have ht := S.thermal
  rcases le_or_gt D S.psi with h|h
  · exact (sub_le_self _ (by positivity)).trans h
  let c := (D-S.psi)/S.τ
  have hs : Ioo a b ⊆ Ioi 0 := fun _ hy => ha.trans hy.1
  have he : ∀ᵐ y ∂volume.restrict (Ioo a b), g r * exp c ≤ S.kernel S.psi y := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    have hpos := ha.trans hy.1
    rw [Slice.kernel,Slice.raw,← mul_assoc,hw,hn]
    refine mul_le_mul (hg (Ioo_subset_Icc_self hy)) (exp_le_exp.mpr ?_) (exp_pos _).le
      (hgr.le.trans (hg (Ioo_subset_Icc_self hy)))
    apply div_le_div₀ (sub_nonneg.mpr (h.le.trans (hd y hy))) (sub_le_sub (hd y hy) le_rfl)
    · exact mul_pos ht (S.mode.bounds hpos).1
    exact mul_le_of_le_one_right ht.le (S.mode.bounds hpos).2
  have hi := S.kernel_integrable S.admissible
  have hz : (b-a)*g r * exp c ≤ 1 := by
    have hn' : IntegrableOn (fun _ : ℝ => g r * exp c) (Ioo a b) :=
      integrableOn_const measure_Ioo_lt_top.ne
    have hm := integral_mono_ae hn' (hi.mono_measure (Measure.restrict_mono_set _ hs)) he
    rw [setIntegral_const,Real.volume_real_Ioo,max_eq_left hba.le,smul_eq_mul,← mul_assoc] at hm
    rw [← S.normalized]
    exact hm.trans (integral_mono_measure (Measure.restrict_mono_set _ hs)
      ((ae_restrict_mem measurableSet_Ioi).mono (fun _ hy => (S.kernel_pos _ hy).le)) hi)
  have hl := log_le_log (mul_pos (mul_pos hba hgr) (exp_pos _)) hz
  rw [log_mul (mul_pos hba hgr).ne' (exp_pos _).ne',log_exp,log_one] at hl
  have hle : c ≤ |log ((b-a)*g r)| := by linarith [neg_le_abs (log ((b-a)*g r))]
  linarith [(div_le_iff₀ ht).mp hle]

end
end LSV.Calibration.CIR
