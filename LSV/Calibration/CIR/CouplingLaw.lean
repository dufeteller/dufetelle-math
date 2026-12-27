/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.CouplingRatio

/-!
# Both prescribed marginals and the conditional mean of the joint density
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


def joint (ν t : ℝ) := Wave.joint base (U ν) t

theorem joint_meas (ν t : ℝ) : Measurable (joint ν t) :=
  (Wave.base_meas.comp (measurable_const.prodMk measurable_fst)).mul
    ((U_meas ν).comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd))

include hν

theorem normalized (t x : ℝ) :
    Integrable (U ν (t,x)) ray ∧ (∫ y, U ν (t,x) y ∂ray) = 1 := by
  obtain ⟨hi,hi'⟩ := Layer.mass hν.1
  obtain ⟨hj,hj'⟩ := mass hν.1 (width_small t).1
  rw [funext (law_eq ν t x)]
  refine ⟨(hi.const_mul _).add (hj.const_mul _),?_⟩
  rw [integral_add (hi.const_mul _) (hj.const_mul _),integral_const_mul,integral_const_mul,
    hi',hj']
  ring

theorem conditional_mean (t x : ℝ) :
    Integrable (fun y => U ν (t,x) y*y) ray ∧ Wave.mean (U ν) (t,x) = M ν t x := by
  obtain ⟨hi,hi'⟩ := Layer.mean hν.1
  obtain ⟨hj,hj'⟩ := first hν.1 (width_small t).1
  have hh : (fun y => U ν (t,x) y*y) = fun y =>
      (1-weight t x)*(gamma ν y*y) + weight t x*(thin ν (width t) y*y) := by
    funext y
    rw [law_eq]
    ring
  rw [Wave.mean,hh]
  refine ⟨(hi.const_mul _).add (hj.const_mul _),?_⟩
  rw [integral_add (hi.const_mul _) (hj.const_mul _),integral_const_mul,integral_const_mul,
    hi',hj',M,norm]
  ring

omit hν in
include ht in
theorem factor (ν y : ℝ) :
    Integrable (fun x => joint ν t (x,y)) ∧ (∫ x, joint ν t (x,y)) = gamma ν y := by
  have hh : (fun x => joint ν t (x,y)) = fun x =>
      base (t,x) * gamma ν y + base (t,x)*weight t x*(thin ν (width t) y - gamma ν y) := by
    funext x
    simp only [joint,Wave.joint,law_eq]
    ring
  obtain ⟨hi,hi'⟩ := gaussian_prob ht
  obtain ⟨hj,hj'⟩ := centered ht
  rw [hh]
  refine ⟨(hi.mul_const _).add (hj.mul_const _),?_⟩
  rw [integral_add (hi.mul_const _) (hj.mul_const _),integral_mul_const,integral_mul_const,
    hi',hj',one_mul,zero_mul,add_zero]

include ht

theorem prob : Wave.JointLaw base (U ν) t := by
  have hp (x y : ℝ) (hy : 0 < y) : 0 < joint ν t (x,y) :=
    mul_pos (base_pos ht.1 x) (U_pos hν ht x hy)
  have he (x : ℝ) : (∫ y, joint ν t (x,y) ∂ray) = base (t,x) := by
    simp only [joint,Wave.joint,integral_const_mul,(normalized hν _ _).2,mul_one]
  obtain ⟨hi,hi'⟩ := gaussian_prob ht
  have hk : Integrable (joint ν t) (volume.prod ray) := by
    refine (integrable_prod_iff (joint_meas ν t).aestronglyMeasurable).2 ⟨ae_of_all _ fun x =>
      (normalized hν t x).1.const_mul (base (t,x)),hi.congr ?_⟩
    filter_upwards with x
    refine (he x).symm.trans (integral_congr_ae ?_)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    exact (Real.norm_of_nonneg (hp x y hy).le).symm
  refine ⟨hp,hk,?_,he⟩
  change (∫ z, joint ν t z ∂volume.prod ray) = 1
  rw [integral_prod _ hk]
  simpa only [he] using hi'

theorem powers (hp : 0 < ν+p) :
    Integrable (fun z => joint ν t z*z.2^p) (volume.prod ray) ∧
    (∫ z, joint ν t z*z.2^p ∂volume.prod ray) = Gamma (ν+p)/Gamma ν := by
  obtain ⟨hi,hi'⟩ := gamma_power hp
  have he (y : ℝ) : (∫ x, joint ν t (x,y)*y^p) = gamma ν y*y^p := by
    rw [integral_mul_const,(factor ht _ _).2]
  have hm : Measurable (fun z => joint ν t z*z.2^p) := (joint_meas ν t).mul
    (measurable_snd.pow_const _)
  have hk : Integrable (fun z => joint ν t z*z.2^p) (volume.prod ray) := by
    refine (integrable_prod_iff' hm.aestronglyMeasurable).2 ⟨ae_of_all _ fun y =>
      (factor ht ν y).1.mul_const (y^p),hi.congr ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    refine (he y).symm.trans (integral_congr_ae (ae_of_all _ fun x => ?_))
    have hu : 0 < joint ν t (x,y) := (prob hν ht).positive x y hy
    exact (Real.norm_of_nonneg (mul_nonneg hu.le (rpow_nonneg (le_of_lt hy) _))).symm
  refine ⟨hk,?_⟩
  rw [integral_prod_symm _ hk]
  simpa only [he] using hi'

end Coupling

end
end LSV.Calibration.CIR
