/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Classical.WeakSpaceTimeMollification
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Smoothing a probability law, including a singular law

The smoothed densities are nonnegative and have exactly unit mass.
Weak convergence therefore implies strong L¹ convergence after smoothing
at any fixed scale. No spatial localization of the kernel is required.
-/

open MeasureTheory Set Real Filter
open scoped Topology ContDiff BoundedContinuousFunction Convolution
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

local instance : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure :=
  Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure ℝ)

def smoothLaw (k : ℕ) (μ : ProbabilityMeasure (ℝ × ℝ)) (z : ℝ × ℝ) :=
  ∫ y, lsvKernel k (z-y) ∂(μ : Measure (ℝ × ℝ))

theorem smoothLaw_nonneg (k : ℕ) (μ : ProbabilityMeasure (ℝ × ℝ)) (z : ℝ × ℝ) :
    0 ≤ smoothLaw k μ z := integral_nonneg fun _ => lsvKernel_nonneg _ _

theorem smoothLaw_mass (k : ℕ) (μ : ProbabilityMeasure (ℝ × ℝ)) :
    Integrable (smoothLaw k μ) volume ∧ (∫ z, smoothLaw k μ z) = 1 := by
  let f (z : (ℝ × ℝ) × (ℝ × ℝ)) := lsvKernel k (z.1-z.2)
  have hm : Measurable f :=
    (lsvKernel_smooth k).continuous.measurable.comp (measurable_fst.sub measurable_snd)
  have he (y : ℝ × ℝ) : (∫ z, f (z,y)) = 1 :=
    (integral_sub_right_eq_self (lsvKernel k) y).trans (lsvKernel_mass k)
  have hi : Integrable f ((volume : Measure (ℝ × ℝ)).prod (μ : Measure (ℝ × ℝ))) := by
    refine (integrable_prod_iff' hm.aestronglyMeasurable).mpr
      ⟨ae_of_all _ fun y => (lsvKernel_integrable k).comp_sub_right y,?_⟩
    refine (integrable_const (1:ℝ)).congr (ae_of_all _ fun y => ?_)
    refine (he y).symm.trans (integral_congr_ae (ae_of_all _ fun z => ?_))
    exact (Real.norm_of_nonneg (lsvKernel_nonneg k _)).symm
  refine ⟨hi.integral_prod_left,?_⟩
  refine (integral_prod f hi).symm.trans ((integral_prod_symm f hi).trans ?_)
  simp only [he,integral_const,probReal_univ,one_smul]

theorem smoothLaw_tendsto (k : ℕ) {μ : ProbabilityMeasure (ℝ × ℝ)}
    {u : ℕ → ProbabilityMeasure (ℝ × ℝ)} (hu : Tendsto u atTop (𝓝 μ)) (z : ℝ × ℝ) :
    Tendsto (fun n => smoothLaw k (u n) z) atTop (𝓝 (smoothLaw k μ z)) := by
  have hc := (lsvKernel_smooth k).continuous
  obtain ⟨C,hC⟩ := (lsvKernel_compact k).exists_bound_of_continuous hc
  let g : (ℝ × ℝ) →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun y => lsvKernel k (z-y)) (hc.comp (continuous_const.sub continuous_id)) C
    (fun y => hC (z-y))
  exact ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hu g

theorem smoothLaw_L1 (k : ℕ) {μ : ProbabilityMeasure (ℝ × ℝ)}
    {u : ℕ → ProbabilityMeasure (ℝ × ℝ)} (hu : Tendsto u atTop (𝓝 μ)) :
    Tendsto (fun n => ∫ z, |smoothLaw k (u n) z - smoothLaw k μ z|) atTop (𝓝 0) := by
  apply nonnegative_L1_of_mass_convergence (fun n => smoothLaw k (u n)) (smoothLaw k μ)
    (fun n => (smoothLaw_mass k _).1) (smoothLaw_mass k _).1
    (fun n => ae_of_all _ (smoothLaw_nonneg k _)) (ae_of_all _ (smoothLaw_nonneg k _))
    (ae_of_all _ (smoothLaw_tendsto k hu))
  simp only [(smoothLaw_mass k _).2]
  exact tendsto_const_nhds

end
end LSV.Interval
