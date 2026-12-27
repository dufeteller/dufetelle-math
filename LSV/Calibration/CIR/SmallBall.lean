/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.Backward
import LSV.Calibration.CIR.Trace

/-!
# Small-ball estimate (2.1), inverse moments and zero occupation
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

namespace Transition
variable {ν c d r : ℝ} {μ η : Measure ℝ} [IsProbabilityMeasure η]

theorem small_ball (H : Transition ν c d μ η) (hr : 0 < r) :
    η.real (Iio r) ≤ exp 1 * laplace η (1/r) := by
  let G (y : ℝ) := exp 1 * exp (-(y*(1/r)))
  have hi : Integrable G η :=
    (integrable_exp H.nonnegative (by positivity : 0 ≤ 1/r)).const_mul _
  calc
    _ = ∫ _ in Iio r, (1:ℝ) ∂η := by rw [setIntegral_const,smul_eq_mul,mul_one]
    _ ≤ ∫ y in Iio r, G y ∂η := by
      refine setIntegral_mono_on (integrable_const _) hi.integrableOn measurableSet_Iio ?_
      intro y hy
      unfold G
      rw [← exp_add,one_le_exp_iff,← mul_div_assoc,mul_one]
      linarith [(div_lt_one hr).mpr (show y < r from hy)]
    _ ≤ ∫ y, G y ∂η := integral_mono_measure Measure.restrict_le_self
      (ae_of_all _ fun y => mul_nonneg (exp_pos _).le (exp_pos _).le) hi
    _ = _ := integral_const_mul _ _

end Transition

namespace FactorEquation
variable {P : Parameters} {Q : ℝ → ProbabilityMeasure ℝ} {T t : ℝ}
  (H : FactorEquation P T Q)
include H

theorem small_ball : ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Ioc 0 T, ∀ r > 0,
    (Q t : Measure ℝ).real (Iio r) ≤ C * min 1 ((r/t)^P.ν) := by
  let a := P.σ^2 * P.d T / 2
  have ha : 0 < a := div_pos (mul_pos (sq_pos_of_pos P.hs) (exp_pos _)) (by norm_num)
  let C := max 1 (exp 1 * a^(-P.ν))
  have hc : 0 < C := one_pos.trans_le (le_max_left ..)
  refine ⟨C,hc,fun s hs r hr => ?_⟩
  have hs₀ := hs.1
  have ht := H.transition hs
  have hl : a*s ≤ P.c s := P.c_lower hs.1.le hs.2
  rw [mul_min_of_nonneg _ _ hc.le,mul_one]
  refine le_min (measureReal_le_one.trans (le_max_left ..)) ?_
  calc
    _ ≤ exp 1 * laplace (Q s) (1/r) := ht.small_ball hr
    _ ≤ exp 1 * ((P.c s)^(-P.ν)*(1/r)^(-P.ν)) := mul_le_mul_of_nonneg_left
      (ht.upper_tail (by positivity)) (exp_pos _).le
    _ ≤ exp 1 * ((a*s)^(-P.ν)*(1/r)^(-P.ν)) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (rpow_le_rpow_of_nonpos (by positivity) hl
        (neg_nonpos.mpr P.positive.le)) (by positivity)) (exp_pos _).le
    _ = exp 1 * a^(-P.ν)*(r/s)^P.ν := by
      rw [mul_rpow ha.le hs₀.le,one_div,inv_rpow hr.le,Real.rpow_neg hr.le,inv_inv,
        div_rpow hr.le hs₀.le,Real.rpow_neg hs₀.le]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)

theorem inverse_moment (ht : t ∈ Ioc 0 T) {p : ℝ} (hp : 0 ≤ p) :
    Integrable (fun y => y^(-p)) (Q t : Measure ℝ) ↔ p < P.ν :=
  (H.transition ht).inverse_moment hp

theorem trace (ht : t ∈ Ioc 0 T) (hν : P.ν ≤ 1)
    {p : ℝ × ℝ → ℝ} (hm : Measurable p) (hi : Integrable p plane)
    (hp : ∀ᵐ z ∂plane, 0 ≤ p z) (hz : ∀ᵐ z ∂plane, z.2 ≤ 0 → p z = 0)
    (hmarg : (plane.withDensity (fun z => ENNReal.ofReal (p z))).snd = (Q t : Measure ℝ)) :
    ¬ ∃ D, Integrable D plane ∧ VerticalDerivative p D :=
  (H.transition ht).no_vertical_derivative hν hm hi hp hz hmarg

/-- Fixed-time positivity does not assert that a sample path never hits zero. -/
theorem occupation {Ω : Type*} [MeasurableSpace Ω] {m : Measure Ω} [IsProbabilityMeasure m]
    (Y : Ω → ℝ → ℝ) (hm : Measurable (Function.uncurry Y))
    (hl : ∀ s ∈ Ioc 0 T, m.map (fun ω => Y ω s) = (Q s : Measure ℝ)) :
    ∀ᵐ ω ∂m, ∀ᵐ s ∂volume.restrict (Icc 0 T), 0 < Y ω s := by
  rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
  have he : ∀ᵐ z ∂(volume.restrict (Ioc 0 T)).prod m, 0 < Y z.2 z.1 := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_lt measurable_const
      (hm.comp measurable_swap))).mpr
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hh := (H.transition hs).positive
    rw [← hl s hs] at hh
    exact ae_of_ae_map ((hm.comp (measurable_id.prodMk measurable_const)).aemeasurable) hh
  exact Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae he)

end FactorEquation

end
end LSV.Calibration.CIR
