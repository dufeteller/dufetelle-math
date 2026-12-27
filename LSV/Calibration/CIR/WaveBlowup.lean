/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.WaveSlice

/-!
# Unbounded distributional pairing on a fixed interior box
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5 (Elliptic PriceEquation SliceLaw)
open V5.Parabolic (Field Pt)
open scoped ContDiff
namespace Wave
variable {x y t s a b c r u : ℝ} {f g : Field}

namespace Frequency
variable (F : Frequency)


theorem window_lower (hr : 0 < r) : r ≤ ∫ t in slab r, window r t := by
  have hh : centre r ⊆ slab r := Icc_subset_Icc (by linarith) (by linarith)
  have he : (∫ t in centre r, window r t) = r := by
    rw [setIntegral_congr_fun (g := fun _ => 1) (show MeasurableSet (centre r) from measurableSet_Icc)
      (fun _ ht => window_one hr ht),setIntegral_const,smul_eq_mul,mul_one,
      centre,Real.volume_real_Icc,max_eq_left (by linarith)]
    ring
  exact he.symm.le.trans (setIntegral_mono_set
    ((window_smooth r).continuous.continuousOn.integrableOn_compact
      (show IsCompact (slab r) from isCompact_Icc))
    (ae_of_all _ fun _ => (cut_range _).1) (ae_of_all _ fun _ hx => hh hx))

theorem action_eq (hr : Fine r) : action F.mass (F.probe r) = ∫ t in slab r, F.response r t := by
  have hi := (F.mass_cont.mul (F.is_probe hr).dt_cont).continuousOn.integrableOn_compact
    (μ := volume.prod volume) compact
  change (∫ z in times ×ˢ prices, F.mass z*dt (F.probe r) z ∂volume.prod volume) = _
  erw [setIntegral_prod _ hi]
  change (∫ t in times, F.response r t) = _
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (s := times)
    (fun t ht => F.response_zero hr (mt (@slab_time r hr t) ht)),
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun t ht => F.response_zero hr ht)]

theorem action_lower {C : ℝ} (hc : 0 ≤ C) (hC : ∀ x, |deriv cut x| ≤ C) (hr : Fine r) :
    1/(36*r)-4*(3*(F.m:ℝ)+2*C) ≤ action F.mass (F.probe r) := by
  let a := 1/(9*r^2)*(1/4)
  let b := 2*((3*(F.m:ℝ)+2*C)/r)
  have hp := hr.1
  have hi := (window_smooth r).continuous.continuousOn.integrableOn_compact (μ := volume)
    (show IsCompact (slab r) from isCompact_Icc)
  have hj := (F.response_cont hr).continuousOn.integrableOn_compact (μ := volume)
    (show IsCompact (slab r) from isCompact_Icc)
  have : IsFiniteMeasure (volume.restrict (slab r)) := by unfold slab; infer_instance
  have hh : ∀ᵐ t ∂volume.restrict (slab r), a*window r t-b ≤ F.response r t := by
    filter_upwards [ae_restrict_mem (show MeasurableSet (slab r) from measurableSet_Icc)] with t ht
    unfold a b
    rw [mul_right_comm _ (1/4:ℝ)]
    exact F.response_bound hc hC hr ht
  have hu := integral_mono_ae ((hi.const_mul a).sub (integrable_const b)) hj hh
  have hv : volume.real (slab r) = 2*r := by
    rw [slab,Real.volume_real_Icc,max_eq_left (by linarith)]
    ring
  simp only [Pi.sub_apply] at hu
  rw [integral_sub (hi.const_mul a) (integrable_const b),integral_const_mul,
    setIntegral_const,hv,smul_eq_mul] at hu
  rw [F.action_eq hr]
  refine le_trans (le_of_eq ?_) ((sub_le_sub
    (mul_le_mul_of_nonneg_left (window_lower hp) (show 0 ≤ a by unfold a; positivity)) le_rfl).trans hu)
  unfold a b
  field_simp
  ring

theorem unbounded : ¬ OrderZero F.mass := by
  rintro ⟨B,hB⟩
  obtain ⟨C,hc,hC⟩ := cut_bound
  let L := B+4*(3*(F.m:ℝ)+2*C)
  let r := min (1/16:ℝ) (1/(36*(|L|+1)))
  have hr : Fine r := ⟨by unfold r; positivity,min_le_left _ _⟩
  have hu := (F.action_lower hc hC hr).trans ((le_abs_self _).trans (hB _ (F.is_probe hr)))
  have hv : |L|+1 ≤ 1/(36*r) := by
    rw [le_div_iff₀ (mul_pos (by norm_num) hr.1)]
    have he := (le_div_iff₀ (by positivity : 0 < 36*(|L|+1))).mp
      (show r ≤ 1/(36*(|L|+1)) from min_le_right _ _)
    linarith
  have hl := le_abs_self L
  unfold L at *
  linarith

end Frequency

end Wave
end
end LSV.Calibration.CIR
