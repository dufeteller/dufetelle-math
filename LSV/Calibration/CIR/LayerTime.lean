/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.LayerPrice

/-!
# Lower bound with arbitrary nonnegative real time exponent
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

variable {m : ℝ}

namespace Frequency
variable (F : Frequency)


def gain (a m : ℝ) := (1/2:ℝ)^m * a / (2*3^F.m)

theorem gain_pos (ha : 0 < a) (m : ℝ) : 0 < F.gain a m := by unfold gain; positivity

theorem total_integrable (a : ℝ) (hr : Fine r) (m : ℝ) :
    IntegrableOn (fun t => t^m*F.total a r t) (slab r) := by
  have hh : ContinuousOn (fun z : Pt => z.1^m*F.paired a r z) (slab r ×ˢ prices) :=
    (continuousOn_fst.rpow_const (fun z hz => Or.inl (show z.1 ≠ 0 by
      linarith [(slab_clock hr hz.1).1]))).mul (F.paired_cont a hr)
  have hi := hh.integrableOn_compact (μ := volume.prod volume) (isCompact_Icc.prod isCompact_Icc)
  rw [IntegrableOn,← Measure.prod_restrict] at hi
  have hu : Integrable (fun t => ∫ x in prices, t^m*F.paired a r (t,x))
      (volume.restrict (slab r)) := hi.integral_prod_left
  simpa only [integral_const_mul,IntegrableOn,total] using hu

theorem time_lower (ha : 0 < a) (hk : 0 ≤ K) (hK : ∀ x, |deriv cut x| ≤ K)
    (hc : 0 ≤ B) (hB : ∀ z ∈ box, |grad background z| ≤ B)
    (hr : Fine r) (hm : 0 ≤ m) :
    F.gain a m/F.width r * r - 2*r*(4*a*F.loss K+2*B) ≤
      ∫ t in slab r, t^m * F.total a r t := by
  let A := F.gain a m/F.width r
  let C := 4*a*F.loss K+2*B
  have hp := hr.1
  have hd := (F.width_small hr).1
  have hl := F.loss_nonneg hk
  have hc' : 0 ≤ C := by unfold C; positivity
  have hi := (window_smooth r).continuous.continuousOn.integrableOn_compact (μ := volume)
    (show IsCompact (slab r) from isCompact_Icc)
  have : IsFiniteMeasure (volume.restrict (slab r)) := by unfold slab; infer_instance
  have hh : ∀ᵐ t ∂volume.restrict (slab r), A*window r t-C ≤ t^m * F.total a r t := by
    filter_upwards [ae_restrict_mem (show MeasurableSet (slab r) from measurableSet_Icc)] with t ht
    have hu := (slab_clock hr ht).1
    have ht₀ : 0 < t := by linarith
    have ht₁ : t ≤ 1 := by linarith [(slab_time hr ht).2]
    have hw : 0 ≤ window r t := (cut_range _).1
    apply le_trans _ (mul_le_mul_of_nonneg_left (F.total_lower ha hk hK hB hr ht)
      (by positivity : 0 ≤ t^m))
    rw [mul_sub]
    apply sub_le_sub _ (mul_le_of_le_one_left hc' (Real.rpow_le_one ht₀.le ht₁ hm))
    have hg : A * window r t = (1/2:ℝ)^m * (a/(2*3^F.m*F.width r) * window r t) := by
      unfold A gain
      ring
    rw [hg]
    exact mul_le_mul_of_nonneg_right (rpow_le_rpow (by norm_num) hu.le hm) (by positivity)
  have hu := integral_mono_ae ((hi.const_mul A).sub (integrable_const C))
    (F.total_integrable a hr m) hh
  have hv : volume.real (slab r) = 2*r := by
    rw [slab,Real.volume_real_Icc,max_eq_left (by linarith)]
    ring
  simp only [Pi.sub_apply] at hu
  rw [integral_sub (hi.const_mul A) (integrable_const C),integral_const_mul,
    setIntegral_const,hv,smul_eq_mul] at hu
  exact (sub_le_sub (mul_le_mul_of_nonneg_left (window_lower hp)
    (div_pos (F.gain_pos ha m) hd).le) le_rfl).trans hu

end Frequency

end Wave
end
end LSV.Calibration.CIR
