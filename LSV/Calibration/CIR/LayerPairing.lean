/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.LayerError

/-!
# Lower bound on the integrated price pairing at a fixed date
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

variable {ν K B : ℝ}

namespace Frequency
variable (F : Frequency)


def paired (a r : ℝ) (z : Pt) :=
  2*a*(F.oscillation z*grad (F.probe r) z) - grad background z*F.probe r z

def total (a r t : ℝ) := ∫ x in prices, F.paired a r (t,x)

theorem subbox (hr : Fine r) : slab r ×ˢ prices ⊆ box :=
  Set.prod_mono (slab_time hr) (Subset.refl _)

theorem paired_cont (a : ℝ) (hr : Fine r) :
    ContinuousOn (F.paired a r) (slab r ×ˢ prices) :=
  (continuousOn_const.mul ((F.osc_cont hr).mul (F.grad_cont hr.1).continuousOn)).sub
    ((background_grad.mono (subbox hr)).mul (F.probe_smooth hr.1).continuous.continuousOn)

theorem osc_average {C : ℝ} (hc : 0 ≤ C) (hC : ∀ x, |deriv cut x| ≤ C)
    (hr : Fine r) (ht : t ∈ slab r) :
    1/(3^F.m*F.width r) * window r t * (1/4) - 2*(F.loss C) ≤ ∫ x in prices, F.oscillation (t,x)*grad (F.probe r) (t,x) := by
  have hm : Continuous (fun x => cut x * cos (F.phase t x)^2) :=
    cut_smooth.continuous.mul ((continuous_cos.comp (continuous_iff_continuousAt.mpr
      fun x => (F.phase_x t x).continuousAt)).pow 2)
  have he : ContinuousOn (fun x => F.oscillation (t,x)*grad (F.probe r) (t,x)) prices :=
    ((F.osc_cont hr).mul (F.grad_cont hr.1).continuousOn).comp
      (continuous_const.prodMk continuous_id).continuousOn (fun _ hx => ⟨ht,hx⟩)
  have hi := hm.continuousOn.integrableOn_compact (μ := volume) (show IsCompact prices from isCompact_Icc)
  have hj := he.integrableOn_compact (μ := volume) (show IsCompact prices from isCompact_Icc)
  let a := 1/(3^F.m*F.width r) * window r t
  let b := F.loss C
  have hh : ∀ᵐ x ∂volume.restrict prices, a*(cut x * cos (F.phase t x)^2)-b ≤
      F.oscillation (t,x)*grad (F.probe r) (t,x) := by
    rw [prices,Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx using
      F.osc_lower hc hC hr ht (abs_lt.mpr hx).le
  have : IsFiniteMeasure (volume.restrict prices) := by unfold prices; infer_instance
  have hu := integral_mono_ae ((hi.const_mul a).sub (integrable_const b)) hj hh
  have hv : volume.real prices = 2 := by rw [prices,Real.volume_real_Icc]; norm_num
  simp only [Pi.sub_apply] at hu
  rw [integral_sub (hi.const_mul a) (integrable_const b),integral_const_mul,
    setIntegral_const,hv,smul_eq_mul] at hu
  have := (F.width_small hr).1
  exact le_trans (sub_le_sub (mul_le_mul_of_nonneg_left (F.average hr ht)
    (show 0 ≤ a from mul_nonneg (by positivity) (cut_range _).1)) le_rfl) hu


theorem total_lower (ha : 0 < a) (hk : 0 ≤ K) (hK : ∀ x, |deriv cut x| ≤ K)
    (hB : ∀ z ∈ box, |grad background z| ≤ B) (hr : Fine r) (ht : t ∈ slab r) :
    a/(2*3^F.m*F.width r) * window r t - (4*a*F.loss K+2*B) ≤ F.total a r t := by
  have he : ContinuousOn (fun x => F.oscillation (t,x)*grad (F.probe r) (t,x)) prices :=
    ((F.osc_cont hr).mul (F.grad_cont hr.1).continuousOn).comp
      (continuous_const.prodMk continuous_id).continuousOn (fun _ hx => ⟨ht,hx⟩)
  have hg : ContinuousOn (fun x => grad background (t,x)*F.probe r (t,x)) prices :=
    (background_grad.mul (F.probe_smooth hr.1).continuous.continuousOn).comp
      (continuous_const.prodMk continuous_id).continuousOn (fun _ hx => ⟨slab_time hr ht,hx⟩)
  have hi := he.integrableOn_compact (μ := volume) (show IsCompact prices from isCompact_Icc)
  have hj := hg.integrableOn_compact (μ := volume) (show IsCompact prices from isCompact_Icc)
  have : IsFiniteMeasure (volume.restrict prices) := by unfold prices; infer_instance
  have hu : (∫ x in prices, grad background (t,x)*F.probe r (t,x)) ≤ 2*B := by
    have hh := integral_mono_ae hj (integrable_const B) (by
      filter_upwards [ae_restrict_mem (show MeasurableSet prices from measurableSet_Icc)] with x hx
      apply (le_abs_self _).trans
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) ((F.is_probe hr).bound _)).trans
        (hB (t,x) ⟨slab_time hr ht,hx⟩))
    rw [setIntegral_const,smul_eq_mul,show volume.real prices = 2 by
      rw [prices,Real.volume_real_Icc]; norm_num] at hh
    exact hh
  rw [total]
  unfold paired
  rw [integral_sub (hi.const_mul _) hj,integral_const_mul]
  refine le_trans (le_of_eq ?_) (sub_le_sub
    (mul_le_mul_of_nonneg_left (F.osc_average hk hK hr ht) (by positivity : 0 ≤ 2*a)) hu)
  ring

end Frequency

end Wave
end
end LSV.Calibration.CIR
