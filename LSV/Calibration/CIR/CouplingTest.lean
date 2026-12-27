/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.CouplingSine

/-!
# The local sine test against arbitrary absolutely continuous competitors
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5.Parabolic (Field Pt)
open Layer (gamma shrink gamma_pos)
open Wave (base base_pos cut cut_range)
namespace Coupling
variable {ν δ a b d s r t x y p B K : ℝ}

variable (hν : ν ∈ Ioc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1)

variable (hd : small d) (hu : t ∈ dates d)


variable {g : ℝ → ℝ}

theorem ac_segment (hd : small d) (hg : AbsolutelyContinuousOnInterval g (-1) 1) :
    AbsolutelyContinuousOnInterval g (-(d^2)) (d^2) := by
  apply hg.mono
  rw [uIcc_of_le (segment_order d),uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)]
  exact seg_in hd

theorem ac_pair (hd : small d) (hg : AbsolutelyContinuousOnInterval g (-1) 1) (t : ℝ) :
    IntegrableOn (fun x => deriv g x * primitive d t x) (segment d) ∧
    (∫ x in segment d, g x*sine t x) = -(∫ x in segment d, deriv g x * primitive d t x) := by
  have hc : ContDiff ℝ 1 (primitive d t) := by unfold primitive; fun_prop
  have hi := ac_segment hd hg
  have he := hi.integral_mul_deriv_eq_deriv_mul hc.contDiffOn.absolutelyContinuousOnInterval
  have hh : deriv (primitive d t) = sine t := funext fun x => (primitive_deriv d t x).deriv
  rw [hh,primitive_left,primitive_right,mul_zero,mul_zero,sub_zero,zero_sub] at he
  constructor
  · rw [segment,integrableOn_Icc_iff_integrableOn_Ioc,
      ← intervalIntegrable_iff_integrableOn_Ioc_of_le (segment_order d)]
    exact hi.intervalIntegrable_deriv.mul_continuousOn hc.continuous.continuousOn
  rw [segment,integral_Icc_eq_integral_Ioc,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (segment_order d),← intervalIntegral.integral_of_le (segment_order d)]
  exact he

include hν

theorem coefficient_cont (ht : t ∈ Icc (0:ℝ) 1) :
    Continuous (fun x => coefficient ν (t,x)) :=
  continuous_exp.div (M_cont ν t).sqrt (fun x => (sqrt_pos.mpr (M_pos hν ht x)).ne')

include hd hu

theorem signal_average (hs : 8*drift ν*d^2 ≤ contrast ν) :
    contrast ν/4*d^2 ≤ ∫ x in segment d, coefficient ν (t,x)*sine t x := by
  let c := (√(M ν t 0))⁻¹
  have hc := coefficient_cont hν (time_mem (active_dates hd hu).1)
  have he := sine_cont t
  have hh : IsCompact (segment d) := isCompact_Icc
  have hi : IntegrableOn (fun x => sine t x ^ 2) (segment d) := (he.pow 2).continuousOn.integrableOn_compact (μ := volume) hh
  have hj : IntegrableOn (fun x => coefficient ν (t,x)*sine t x) (segment d) := (hc.mul he).continuousOn.integrableOn_compact (μ := volume) hh
  have hk := he.continuousOn.integrableOn_compact (μ := volume) hh
  have : IsFiniteMeasure (volume.restrict (segment d)) := by unfold segment; infer_instance
  have hf := integral_mono_ae ((hi.const_mul (contrast ν)).sub (integrable_const (drift ν*d^2)))
    (hj.sub (hk.const_mul c)) (by
      filter_upwards [ae_restrict_mem hh.measurableSet] with x hx
      simp only [Pi.sub_apply,← sub_mul]
      exact signal_point hν hd hu hx)
  simp only [Pi.sub_apply] at hf
  rw [integral_sub (hi.const_mul _) (integrable_const _),integral_sub hj (hk.const_mul _),
    integral_const_mul,integral_const_mul c,zero_sine,mul_zero,sub_zero,setIntegral_const,
    segment_length,smul_eq_mul] at hf
  linarith only [hf,mul_le_mul_of_nonneg_left (square_lower hd hu) (contrast_pos hν).le,
    mul_le_mul_of_nonneg_right hs (sq_nonneg d)]

end Coupling

end
end LSV.Calibration.CIR
