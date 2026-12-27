/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.WaveErrors
import LSV.Calibration.CIR.WaveAverage

/-!
# Price average of the mass against the moving time derivative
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


def response (r t : ℝ) := ∫ x in prices, F.mass (t,x)*dt (F.probe r) (t,x)

theorem response_cont (hr : Fine r) : Continuous (F.response r) := by
  apply continuous_parametric_integral_of_continuous _ isCompact_Icc
  exact F.mass_cont.mul (F.is_probe hr).dt_cont

theorem response_zero (hr : Fine r) (ht : t ∉ slab r) : F.response r t = 0 := by
  have he (x : ℝ) : dt (F.probe r) (t,x) = 0 :=
    image_eq_zero_of_notMem_tsupport (f := dt (F.probe r)) fun h =>
      ht (F.probe_support hr.1 (tsupport_fderiv_apply_subset ℝ _ h)).1
  simp only [response,he,mul_zero,integral_zero]

theorem response_bound {C : ℝ} (hc : 0 ≤ C) (hC : ∀ x, |deriv cut x| ≤ C)
    (hr : Fine r) (ht : t ∈ slab r) :
    1/(9*r^2) * window r t * (1/4) - 2*((3*(F.m:ℝ)+2*C)/r) ≤ F.response r t := by
  have hm : Continuous (fun x => cut x * cos (F.phase t x)^2) :=
    cut_smooth.continuous.mul ((continuous_cos.comp (continuous_iff_continuousAt.mpr
      fun x => (F.phase_x t x).continuousAt)).pow 2)
  have he : Continuous (fun x => F.mass (t,x)*dt (F.probe r) (t,x)) :=
    (F.mass_cont.mul (F.is_probe hr).dt_cont).comp (continuous_const.prodMk continuous_id)
  have hi := hm.continuousOn.integrableOn_compact (μ := volume) (show IsCompact prices from isCompact_Icc)
  have hj := he.continuousOn.integrableOn_compact (μ := volume) (show IsCompact prices from isCompact_Icc)
  let a := 1/(9*r^2) * window r t
  let b := (3*(F.m:ℝ)+2*C)/r
  have hh : ∀ᵐ x ∂volume.restrict prices, a*(cut x * cos (F.phase t x)^2)-b ≤
      F.mass (t,x)*dt (F.probe r) (t,x) := by
    rw [prices,Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx using
      F.product_lower hc hC hr ht (abs_lt.mpr hx)
  have : IsFiniteMeasure (volume.restrict prices) := by unfold prices; infer_instance
  have hu := integral_mono_ae ((hi.const_mul a).sub (integrable_const b)) hj hh
  have hv : volume.real prices = 2 := by rw [prices,Real.volume_real_Icc]; norm_num
  simp only [Pi.sub_apply] at hu
  rw [integral_sub (hi.const_mul a) (integrable_const b),integral_const_mul,
    setIntegral_const,hv,smul_eq_mul] at hu
  exact le_trans (sub_le_sub (mul_le_mul_of_nonneg_left (F.average hr ht)
    (show 0 ≤ a from mul_nonneg (by positivity) (cut_range _).1)) le_rfl) hu

end Frequency

end Wave
end
end LSV.Calibration.CIR
