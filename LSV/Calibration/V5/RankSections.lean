/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.PriceCenter
import LSV.Interval.PlaneSections

/-!
# Weak derivatives of a conditional density on the full plane
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
open LSV.Interval (Point SectionDerivative)
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace LSV.Calibration.V5
noncomputable section

variable {d : Data} {P : Potential d} {D : Directions d} {ι : Type} [Fintype ι]


open LSV.Interval (testDx testDx_spec testDy testDy_spec)
open scoped ContDiff

namespace Stage
variable (A : Stage P ι) (φ : ι → smoothCompactTests)
  (hφ : A.test = fun i => boundedTest (φ i))
  (v : ι → ℝ)
  (hL : (P.rate + 4*P.alpha) * d.T^2 ≤ A.L)

include hφ in
theorem log_price_formula (x y : ℝ) :
    log (A.density (A.input v x) y) = spatial φ v A.scale (x,y) -
      A.L / A.scale * P.U (A.t,y) - (A.deviation v x + A.psi 0 0) / A.scale := by
  change log (exp (A.exponent v x y) / A.partition v x) = _
  rw [log_div (exp_pos _).ne' (A.partition_pos _ _).ne',log_exp,deviation,sub_add_cancel,
    spatial_apply,psi,scale,mul_div_cancel_left₀ _ (sq_pos_of_pos A.ht.1).ne',exponent,hφ,sub_div]
  rw [div_mul_eq_mul_div]
  rfl

include hφ in
theorem price_density_section (y : ℝ) :
    SectionDerivative univ (fun x => A.density (A.input v x) y)
      (fun x => A.density (A.input v x) y * A.ordinary φ (A.input v x) y) := by
  have hc := (A.spatial_test φ hφ v).1
  apply Interval.SectionDerivative.exp_of_log _ (fun x => A.density_pos _ _)
  apply Interval.SectionDerivative.smooth_line
  · simp_rw [A.log_price_formula φ hφ]
    exact (((spatial φ v A.scale).property.1.comp
      (contDiff_id.prodMk contDiff_const)).sub contDiff_const |>.sub
        ((hc.add contDiff_const).div_const _)).of_le (by simp)
  intro x
  have hd := (hc.differentiable (by simp) x).hasDerivAt
  rw [A.spatial_dx φ hφ v x] at hd
  have hh := (hd.add_const (A.psi 0 0)).div_const A.scale
  rw [mul_div_cancel_left₀ _ A.scale_pos.ne',A.first_eq] at hh
  simp_rw [A.log_price_formula φ hφ]
  have he := testDx_spec (spatial φ v A.scale) x y
  rw [A.price_first] at he
  exact (he.sub_const _).sub hh

include hφ hL in
theorem factor_test (x : ℝ) (g : smoothCompactTests) :
    (∫ y in d.I, A.density (A.input v x) y * A.vertical φ (A.input v x) y * g (x,y)) =
      -(∫ y in d.I, A.density (A.input v x) y * testDy g (x,y)) := by
  let z := A.input v x
  have hb (f : smoothCompactTests) : Grade P z.1 0 (fun y => f (x,y)) :=
    Grade.bounded (f.property.1.continuous.measurable.comp
      (measurable_const.prodMk measurable_id)) (norm_nonneg (boundedTest f))
        (fun y => (boundedTest f).norm_coe_le_norm (x,y))
  have he := A.parts hL (z := z) (A.density_section φ hφ z) (A.grade_vertical φ z).1
    (hb g) (hb (testDy g)) (by decide) (by decide)
    (d.section_C1 (fun y _ => testDy_spec g x y)
      ((testDy g).property.1.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn)
  rw [A.law_average,A.law_average] at he
  simp only [mul_assoc]
  exact neg_eq_iff_eq_neg.mp he.symm

end Stage
end
end LSV.Calibration.V5
