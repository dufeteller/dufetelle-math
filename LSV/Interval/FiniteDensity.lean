/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.FluxMeasurability
import LSV.Interval.Calibration
import LSV.Interval.ScalarDensity

/-!
# Actual finite-rank densities and their price marginals

The factor is integrated only over its open interval. We turn off the
density before the starting time. This gives an L¹ function on a common
cylinder without adding a density assumption on the initial law.
-/

open MeasureTheory Set Real Filter
open scoped Topology
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

variable {d : Model} {P : Potential d} {ι : Type*} [Fintype ι]
variable {Q : ℝ → ProbabilityMeasure ℝ}

theorem Model.ae_clock (d : Model) : ∀ᵐ t ∂d.clock, t ∈ Ioc 0 d.T := by
  rw [Model.clock, ← Measure.restrict_congr_set Ioc_ae_eq_Icc]
  exact ae_restrict_mem measurableSet_Ioc

namespace Window
variable (W : Window P ι) (q : PriceDensity d.T Q) (θ : ℝ → ι → ℝ)

def joint (z : Cylinder) : ℝ :=
  if z.1.1 ∈ Icc W.τ d.T then q.q z.1 * (W.state θ z.1).u z.2 else 0

theorem joint_measurable (hc : Continuous θ) : Measurable (W.joint q θ) :=
  ((q.measurable.comp measurable_fst).mul (W.u_measurable hc)).ite
    ((measurable_fst.comp measurable_fst) measurableSet_Icc) measurable_const

omit [Fintype ι] in
theorem live {t : ℝ} (ht : t ∈ Icc W.τ d.T) : t ∈ Ioc 0 d.T :=
  ⟨W.hτ.1.trans_le ht.1,ht.2⟩

theorem joint_nonneg (z : Cylinder) : 0 ≤ W.joint q θ z := by
  unfold joint
  split_ifs with h
  · exact (mul_pos (q.positive _ (W.live h) _) ((W.state θ z.1).u_pos _)).le
  · exact le_rfl

theorem joint_marginal {t : ℝ} (ht : t ∈ Icc W.τ d.T) (x : ℝ) :
    d.marginal (W.joint q θ) (t,x) = q.q (t,x) := by
  simp only [Model.marginal,joint,ht,ite_true,integral_const_mul,Fibre.mass,mul_one]

theorem joint_fibre (w : ℝ × ℝ) : Integrable (fun y => W.joint q θ (w,y)) d.factor := by
  by_cases h : w.1 ∈ Icc W.τ d.T
  · simp only [joint,h,ite_true]
    exact (W.state θ w).integrable_u.const_mul _
  · simp only [joint,h,ite_false]
    exact integrable_zero _ _ _

theorem joint_slice (hc : Continuous θ) {t : ℝ} (ht : t ∈ Icc W.τ d.T) :
    Integrable (Model.slice (W.joint q θ) t) d.plane ∧
    (∫ w, Model.slice (W.joint q θ) t w ∂d.plane) = 1 ∧
    (d.sliceLaw (W.joint q θ) t).map Prod.fst = (Q t : Measure ℝ) := by
  have hm : Measurable (Model.slice (W.joint q θ) t) :=
    (W.joint_measurable q θ hc).comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  have he (x : ℝ) : (∫ y, Model.slice (W.joint q θ) t (x,y) ∂d.factor) = q.q (t,x) :=
    W.joint_marginal q θ ht x
  have hi : Integrable (Model.slice (W.joint q θ) t) d.plane := by
    refine (integrable_prod_iff hm.aestronglyMeasurable).mpr
      ⟨ae_of_all _ fun x => W.joint_fibre q θ (t,x),?_⟩
    refine (q.integrable _ (W.live ht)).congr (ae_of_all _ fun x => ?_)
    refine (he x).symm.trans ?_
    exact integral_congr_ae (ae_of_all _ fun y =>
      (Real.norm_of_nonneg (W.joint_nonneg q θ ((t,x),y))).symm)
  refine ⟨hi,?_,?_⟩
  · rw [integral_prod _ hi]
    simp_rw [he]
    exact q.mass _ (W.live ht)
  · rw [d.slice_marginal (W.joint_measurable q θ hc) hi
      (ae_of_all _ fun w => W.joint_nonneg q θ ((t,w.1),w.2))]
    simp_rw [W.joint_marginal q θ ht]
    exact q.law _ (W.live ht)

theorem joint_integrable (hc : Continuous θ) : Integrable (W.joint q θ) d.cylinder := by
  refine (integrable_prod_iff (W.joint_measurable q θ hc).aestronglyMeasurable).mpr
    ⟨ae_of_all _ (W.joint_fibre q θ),?_⟩
  rw [d.base_eq]
  have hm := (((W.joint_measurable q θ hc).norm).stronglyMeasurable.integral_prod_right'
    (ν := d.factor)).aestronglyMeasurable (μ := d.clock.prod (volume : Measure ℝ))
  have he (t x : ℝ) : (∫ y, ‖W.joint q θ ((t,x),y)‖ ∂d.factor) =
      if t ∈ Icc W.τ d.T then q.q (t,x) else 0 := by
    simp_rw [Real.norm_of_nonneg (W.joint_nonneg q θ _)]
    split_ifs with ht
    · exact W.joint_marginal q θ ht x
    · simp [joint,ht]
  refine (integrable_prod_iff hm).mpr ⟨ae_of_all _ fun t => ?_,?_⟩
  · simp_rw [he]
    by_cases h : t ∈ Icc W.τ d.T
    · simpa only [h,ite_true] using q.integrable _ (W.live h)
    · simp [h]
  · apply (integrable_const (1 : ℝ)).mono'
    · exact hm.norm.integral_prod_right'
    · refine ae_of_all _ fun t => ?_
      simp_rw [he]
      by_cases h : t ∈ Icc W.τ d.T
      · simp only [h,ite_true,Real.norm_of_nonneg (q.positive t (W.live h) _).le,
          q.mass _ (W.live h),norm_one]
        exact le_rfl
      · simp [h]

end Window
end
end LSV.Interval
