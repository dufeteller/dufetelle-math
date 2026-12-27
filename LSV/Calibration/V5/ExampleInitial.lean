/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.ExampleBounds

/-!
# Singular initial law in Remark 2

The initial price coordinate is zero. The factor has density 1/y² on
(1,∞), equivalent to the closed-ray convention for Lebesgue measure.
It has finite logarithmic energy and infinite second moment.
-/

open MeasureTheory Set Real
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 650000
namespace LSV.Calibration.V5.Logarithmic
noncomputable section

def tailLaw : Measure ℝ :=
  (volume.restrict (Ioi (1:ℝ))).withDensity fun y => ENNReal.ofReal (y^(-(2:ℝ)))

theorem tail_probability : IsProbabilityMeasure tailLaw := by
  constructor
  rw [tailLaw,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal
      (integrableOn_Ioi_rpow_of_lt (by norm_num : -(2:ℝ) < -1) zero_lt_one) ?_,
    integral_Ioi_rpow_of_lt (by norm_num) zero_lt_one]
  · norm_num
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  exact rpow_nonneg ((zero_lt_one.trans (show 1 < y from hy)).le) _

theorem tail_integrable_iff {f : ℝ → ℝ} :
    Integrable f tailLaw ↔ IntegrableOn (fun y => (y^2)⁻¹ * f y) (Ioi (1:ℝ)) := by
  rw [tailLaw,integrable_withDensity_iff_integrable_smul₀' (by fun_prop)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply integrable_congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  have hp := (zero_lt_one.trans (show 1 < y from hy)).le
  rw [smul_eq_mul,ENNReal.toReal_ofReal (rpow_nonneg hp _),rpow_neg hp,rpow_two]

theorem tail_second : ¬ Integrable (fun y => y^2) tailLaw := by
  rw [tail_integrable_iff]
  intro hi
  have hh : IntegrableOn (fun y : ℝ => y^(0:ℝ)) (Ioi (1:ℝ)) := by
    refine Integrable.congr hi ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hp := zero_lt_one.trans (show 1 < y from hy)
    rw [inv_mul_cancel₀ (by positivity),rpow_zero]
  have := (integrableOn_Ioi_rpow_iff zero_lt_one).mp hh
  norm_num at this

theorem potential_upper {y : ℝ} (hy : 1 < y) : U y ≤ 8*√y := by
  have hp := zero_lt_one.trans (show 1 < y from hy)
  have h₁ : log (1+y^2) ≤ log 2 + 2*log y := by
    have he := log_le_log (by positivity : 0 < 1+y^2)
      (by nlinarith : 1+y^2 ≤ 2*y^2)
    rw [log_mul (by norm_num) (by positivity),log_pow] at he
    norm_num at he
    exact he
  have h₂ := log_le_sub_one_of_pos (by positivity : 0 < 1+1/y)
  have h₃ := log_le_rpow_div hp.le (by norm_num : (0:ℝ)<1/2)
  rw [← sqrt_eq_rpow] at h₃
  have hs : 1 ≤ √y := by simpa using sqrt_le_sqrt hy.le
  unfold U D
  linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2),
    show (1:ℝ)/y ≤ 1 from (div_le_iff₀ hp).mpr (by linarith)]

theorem tail_potential : Integrable U tailLaw := by
  rw [tail_integrable_iff]
  have hi := integrableOn_Ioi_rpow_of_lt (by norm_num : -(2:ℝ)+1/2 < -1) zero_lt_one
  refine (hi.const_mul 8).mono' (by unfold U D; fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  have hp := zero_lt_one.trans (show 1 < y from hy)
  have hu := zero_le_one.trans ((D_lower y).trans (D_le_U hp))
  rw [norm_of_nonneg (by positivity : 0 ≤ (y^2)⁻¹ * U y),rpow_add hp,
    rpow_neg hp.le,rpow_two,← sqrt_eq_rpow]
  linarith only [mul_le_mul_of_nonneg_left (potential_upper hy)
    (by positivity : 0 ≤ (y^2)⁻¹)]

def initialLaw : ProbabilityMeasure (ℝ × ℝ) :=
  ⟨tailLaw.map (fun y => (0,y)),by
    constructor
    rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, preimage_univ]
    exact tail_probability.measure_univ⟩

theorem initial {T : ℝ} (hT : 0 < T) : (potential hT).Initial initialLaw := by
  have hm : Measurable (fun y : ℝ => ((0:ℝ),y)) := measurable_const.prodMk measurable_id
  refine ⟨?_,?_,?_⟩
  · change ∀ᵐ w ∂tailLaw.map (fun y => ((0:ℝ),y)), w.2 ∈ Ioi (0:ℝ)
    apply (ae_map_iff hm.aemeasurable (measurable_snd measurableSet_Ioi)).mpr
    apply (withDensity_absolutelyContinuous _ _).ae_le
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    exact zero_lt_one.trans (show 1 < y from hy)
  · change Integrable (fun w : ℝ × ℝ => exp w.1) (tailLaw.map (fun y => (0,y)))
    rw [integrable_map_measure (by fun_prop) hm.aemeasurable]
    let := tail_probability
    exact integrable_const (exp (0:ℝ))
  · change Integrable (fun w : ℝ × ℝ => U w.2) (tailLaw.map (fun y => (0,y)))
    rw [integrable_map_measure (by unfold U D; fun_prop) hm.aemeasurable]
    exact tail_potential

end
end LSV.Calibration.V5.Logarithmic
