/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.EnergyRate

/-!
# Integration of the finite-dimensional energy rate against the price law
-/

open MeasureTheory Set Real
open LSV.Interval (Point SectionDerivative)
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace LSV.Calibration.V5
noncomputable section

variable {d : Data} {P : Potential d} {D : Directions d} {ι : Type} [Fintype ι]


open scoped ContDiff

theorem Regular.integrable {f : Inputs d ι → ℝ} (hf : Regular f)
    (t : Ioc (0:ℝ) d.T) (v : ι → ℝ) (ν : Measure ℝ) [IsFiniteMeasure ν] :
    Integrable (fun x => f (t,v,x)) ν := by
  obtain ⟨K,_,k⟩ := hf.bounded ‖v‖
  refine (integrable_const K).mono' (hf.measurable.comp
    (measurable_const.prodMk (measurable_const.prodMk measurable_id))).aestronglyMeasurable ?_
  exact ae_of_all _ fun x => k (t,v,x) le_rfl

namespace Stage
variable (A : Stage P ι) (φ : ι → smoothCompactTests)
  (hφ : A.test = fun i => boundedTest (φ i))
  (v : ι → ℝ)
  (hL : (P.rate + 4*P.alpha) * d.T^2 ≤ A.L)
  {B : Bounds P D}
variable (Q : ProbabilityMeasure ℝ)

include hL in
theorem entropy_integrable :
    Integrable (fun x => ∫ y, log (A.density (A.input v x) y) ∂A.law (A.input v x))
      (Q : Measure ℝ) := by
  have he := (A.admissible Q hL v).entropy
  change Integrable _ ((Q : Measure ℝ).prod (volume.restrict d.I)) at he
  refine he.integral_prod_left.congr (ae_of_all _ fun x => ?_)
  dsimp only
  rw [A.law_average]
  exact integral_congr_ae (ae_of_all _ fun y => by
    dsimp only
    rw [A.density_eq]
    rfl)

include hφ in
theorem average_integrable {f : ℝ → ℝ}
    (hi : Integrable f (A.law (A.input 0 0))) (hm : Measurable f) :
    Integrable (fun x => ∫ y, f y ∂A.law (A.input v x)) (Q : Measure ℝ) := by
  let z := spatial φ v A.scale
  let K := exp ‖boundedTest z‖
  let r (w : ℝ × ℝ) := exp (z w) * f w.2
  have mr : Measurable r := z.property.1.continuous.measurable.exp.mul (hm.comp measurable_snd)
  have he (x : ℝ) : (∫ y, f y ∂A.law (A.input v x)) =
      (∫ y, r (x,y) ∂A.law (A.input 0 0)) / A.relativePartition v x := by
    rw [eq_div_iff (A.relative_positive v x).ne',mul_comm]
    exact (A.relative_average φ hφ v x f).symm
  have mp : Measurable (A.relativePartition v) :=
    (A.partition_meas _).div_const _
  simp_rw [he]
  refine (integrable_const ((∫ y, K * ‖f y‖ ∂A.law (A.input 0 0))*A.cap v)).mono'
    (mr.stronglyMeasurable.integral_prod_right'.measurable.div mp).aestronglyMeasurable ?_
  refine ae_of_all _ fun x => ?_
  have hp := A.relative_positive v x
  have hb : (A.relativePartition v x)⁻¹ ≤ A.cap v := by
    rw [relativePartition,inv_div,div_le_iff₀ (A.partition_pos v x)]
    exact A.partition_lower v x
  rw [norm_div,Real.norm_of_nonneg hp.le,div_eq_mul_inv]
  refine mul_le_mul (norm_integral_le_of_norm_le (hi.norm.const_mul K) ?_) hb
    (inv_nonneg.mpr hp.le) (integral_nonneg (fun _ => mul_nonneg (exp_pos _).le (norm_nonneg _)))
  refine ae_of_all _ fun y => ?_
  rw [show r (x,y) = exp (z (x,y)) * f y from rfl,norm_mul,Real.norm_of_nonneg (exp_pos _).le]
  exact mul_le_mul_of_nonneg_right
    (exp_le_exp.mpr ((le_abs_self _).trans ((boundedTest z).norm_coe_le_norm _))) (norm_nonneg _)

include hφ hL in
theorem timePart_integrable : Integrable (A.timePart v) (Q : Measure ℝ) := by
  have hg := (Grade.fields P (Ioc_subset_Icc_self A.ht)).2.2.1
  have hi := A.integrable_grade hL (z := A.input 0 0) hg (by decide)
  exact ((A.entropy_integrable v hL Q).const_mul _).fun_add
    ((A.average_integrable φ hφ v Q hi hg.measurable).const_mul _)

include hφ in
theorem scalarPart_integrable (H : Target d) :
    Integrable (A.scalarPart v) (Q : Measure ℝ) := by
  obtain ⟨hc,hk⟩ := A.spatial_test φ hφ v
  have hd : ContDiff ℝ ∞ (deriv (A.deviation v)) := hc.deriv'
  have hdd : ContDiff ℝ ∞ (deriv (deriv (A.deviation v))) := hd.deriv'
  have hg := (hdd.continuous.sub hd.continuous)
  have hK := hk.deriv.deriv.sub hk.deriv
  have hi := hg.integrable_of_hasCompactSupport (μ := (Q : Measure ℝ)) hK
  have hm := (d.ma.comp (measurable_const (a := A.t) |>.prodMk measurable_id)).div_const (2:ℝ)
  refine (hi.norm.const_mul (H.amax/2)).mono' (hm.mul hg.measurable).aestronglyMeasurable ?_
  refine ae_of_all _ fun x => ?_
  have ha := H.bounds _ (Ioc_subset_Icc_self A.ht) x
  rw [scalarPart,norm_mul,Real.norm_of_nonneg (div_nonneg (H.amin_pos.le.trans ha.1) (by norm_num))]
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ha.2 (by norm_num)) (norm_nonneg _)

include hφ hL in
theorem supply_integrable (B : Bounds P D) (H : Target d) :
    Integrable (A.supply φ v) (Q : Measure ℝ) := by
  have hi : Integrable (fun x => ∑ i, v i * A.generator (φ i) (A.input v x)) (Q : Measure ℝ) :=
    integrable_finsetSum _ fun i _ =>
      ((A.generator_regular hL B H (φ i)).integrable ⟨A.t,A.ht⟩ v _).const_mul _
  exact (hi.fun_add (A.timePart_integrable φ hφ v hL Q)).sub
    (A.scalarPart_integrable φ hφ v Q H)

end Stage
end
end LSV.Calibration.V5
