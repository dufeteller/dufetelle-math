/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.WaveWindow

/-!
# Tests moving with the phase on a shrinking time interval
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


def probe (r : ℝ) (z : Pt) := window r z.1 * cut z.2 * sin (F.phase z.1 z.2)
def lead (t x : ℝ) := (2*(F.m:ℝ)-1)+F.m*F.speed t*x

theorem probe_support (hr : 0 < r) : tsupport (F.probe r) ⊆ slab r ×ˢ prices := by
  refine closure_minimal ?_ (isClosed_Icc.prod isClosed_Icc)
  rintro ⟨t,x⟩ h
  exact ⟨window_support hr (subset_tsupport _ (fun he => h (by simp [probe,he]))),
    cut_support (subset_tsupport _ (fun he => h (by simp [probe,he])))⟩

theorem probe_smooth (hr : 0 < r) : ContDiff ℝ ∞ (F.probe r) := by
  rw [contDiff_iff_contDiffAt]
  rintro ⟨t,x⟩
  rcases le_or_gt t (1/2) with ht|ht
  · apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    have hu : ∀ᶠ z : Pt in 𝓝 (t,x), z.1 < 1/2+r :=
      continuous_fst.continuousAt.eventually (gt_mem_nhds (by dsimp; linarith))
    filter_upwards [hu] with z hz
    exact image_eq_zero_of_notMem_tsupport (fun h => hz.not_ge (F.probe_support hr h).1.1)
  have hc : ContDiffAt ℝ ∞ clock t := by
    refine (show ContDiffAt ℝ ∞ (fun v => v-1/2) t by fun_prop).congr_of_eventuallyEq ?_
    exact (lt_mem_nhds ht).mono fun _ hz => clock_eq hz
  have hh : ContDiffAt ℝ ∞ (fun z : Pt => clock z.1) (t,x) := by
    change ContDiffAt ℝ ∞ (clock ∘ Prod.fst) (t,x)
    exact hc.comp (t,x) contDiffAt_fst
  have hw : ContDiffAt ℝ ∞ (fun z : Pt => F.length z.1) (t,x) := hh.pow _
  have hp := F.length_pos ht
  exact (((window_smooth r).comp contDiff_fst).contDiffAt.mul (cut_smooth.comp contDiff_snd).contDiffAt).mul
    (((contDiffAt_snd.div hw hp.ne').add (hh.div (hw.pow 2) (pow_ne_zero _ hp.ne'))).sin)

theorem is_probe (hr : Fine r) : Probe (F.probe r) := by
  refine ⟨F.probe_smooth hr.1,(F.probe_support hr.1).trans
    (Set.prod_mono (slab_time hr) (Subset.refl _)),fun x => ?_,fun x => ?_,?_⟩
  · exact image_eq_zero_of_notMem_tsupport fun h => by
      have hh := (F.probe_support hr.1 h).1.1
      dsimp at hh
      linarith [hr.1]
  · exact image_eq_zero_of_notMem_tsupport fun h => by
      have hh := (F.probe_support hr.1 h).1.2
      dsimp at hh
      linarith [hr.2]
  rintro ⟨t,x⟩
  rw [probe,abs_mul,abs_mul,abs_of_nonneg (cut_range _).1,window,abs_of_nonneg (cut_range _).1]
  exact (mul_le_of_le_one_left (abs_nonneg _)
    ((mul_le_of_le_one_left (cut_range _).1 (cut_range _).2).trans (cut_range _).2)).trans
      (abs_sin_le_one _)

theorem probe_dt (hr : 0 < r) (ht : 1/2 < t) (x : ℝ) :
    dt (F.probe r) (t,x) =
      cut x * (deriv cut (position r t)/r * sin (F.phase t x) -
        window r t * cos (F.phase t x) * F.lead t x / F.length t^2) := by
  have hp : HasDerivAt (position r) (1/r) t :=
    (((hasDerivAt_id' t).sub_const (1/2)).sub_const (2*r)).div_const r
  have hw := ((cut_smooth.differentiable (by simp) _).hasDerivAt.comp t hp)
  have hx := (hw.mul_const (cut x)).mul (F.time_phase ht x).sin
  have he := (has_dt (z := (t,x)) (F.probe_smooth hr).contDiffAt).unique hx
  rw [he]
  simp only [Function.comp_apply,window,lead]
  ring

end Frequency

end Wave
end
end LSV.Calibration.CIR
