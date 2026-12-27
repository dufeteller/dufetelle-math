/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.ContinuousSpatialDerivatives
import LSV.PlanarEulerNormalizedCoefficients
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Continuity of the spatial jets of cell averages, including at the
zero-length limit. -/

open MeasureTheory Set Filter
open scoped ContDiff Topology

noncomputable section

namespace LSV

/-- Write a variable-length average as an integral on a fixed interval.
At zero length its value is the unaveraged field. -/
def continuousCellAverage {E F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : ℝ × E → F) (p : (ℝ × ℝ) × E) : F :=
  ∫ u in Icc (0 : ℝ) 1, f (p.1.1 + p.1.2*u,p.2)

theorem continuousCellAverage_eq_div {E F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : ℝ × E → F)
    (t h : ℝ) (hh : 0 < h) (x : E) :
    continuousCellAverage f ((t,h),x) = h⁻¹ • ∫ s in Ioc t (t+h), f (s,x) := by
  unfold continuousCellAverage
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le zero_le_one]
  rw [intervalIntegral.integral_comp_add_mul (fun s => f (s,x)) hh.ne' t]
  simp only [mul_zero,mul_one,add_zero]
  rw [intervalIntegral.integral_of_le (le_add_of_nonneg_right hh.le)]

theorem continuous_continuousCellAverage {E F : Type*} [TopologicalSpace E] [FirstCountableTopology E]
    [LocallyCompactSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : ℝ × E → F) (h : Continuous f) : Continuous (continuousCellAverage f) :=
  continuous_parametric_integral_of_continuous
    (f := fun (p : (ℝ × ℝ) × E) (u : ℝ) => f (p.1.1+p.1.2*u,p.2)) (h.comp (by fun_prop)) isCompact_Icc

private theorem hasFDerivAt_continuousCellAverage {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : ℝ × E → F) (D : ℝ × E → E →L[ℝ] F)
    (hf : Continuous f) (hD : Continuous D)
    (hdf : ∀ t x, HasFDerivAt (fun y => f (t,y)) (D (t,x)) x)
    (B : ℝ) (hB : ∀ t x, ‖D (t,x)‖ ≤ B) (a : ℝ × ℝ) (x : E) :
    HasFDerivAt (fun y => continuousCellAverage f (a,y)) (continuousCellAverage D (a,x)) x := by
  let μ := volume.restrict (Icc (0 : ℝ) 1)
  have hc (y : E) : Continuous (fun u : ℝ => f (a.1+a.2*u,y)) := hf.comp (by fun_prop)
  have hd : Continuous (fun u : ℝ => D (a.1+a.2*u,x)) := hD.comp (by fun_prop)
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le (s := univ)
    (μ := μ) (bound := fun _ => B) univ_mem
    (Eventually.of_forall (fun y => (hc y).aestronglyMeasurable))
    ((hc x).continuousOn.integrableOn_compact isCompact_Icc) hd.aestronglyMeasurable
    (ae_of_all _ (fun u y _ => hB (a.1+a.2*u) y)) (integrable_const B)
    (ae_of_all _ (fun u y _ => hdf (a.1+a.2*u) y))

/-- The averaged field has exactly the averaged first and second spatial
derivatives, even if the original time dependence is merely continuous. -/
theorem ContinuousSpatialDerivatives.cellAverage {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [LocallyCompactSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : ℝ × E → F) (hf : ContinuousSpatialDerivatives f univ)
    (B : ℝ) (hB : ∀ t x,
      ‖fderiv ℝ (fun y => f (t,y)) x‖ ≤ B ∧
      ‖fderiv ℝ (fderiv ℝ (fun y => f (t,y))) x‖ ≤ B) :
    let D := fun p : ℝ × E => fderiv ℝ (fun y => f (p.1,y)) p.2
    let H := fun p : ℝ × E => fderiv ℝ (fderiv ℝ (fun y => f (p.1,y))) p.2
    ContinuousSpatialDerivatives (continuousCellAverage f) univ ∧
    (∀ a, fderiv ℝ (fun y => continuousCellAverage f (a,y)) =
      fun x => continuousCellAverage D (a,x)) ∧
    (∀ a, fderiv ℝ (fderiv ℝ (fun y => continuousCellAverage f (a,y))) =
      fun x => continuousCellAverage H (a,x)) := by
  intro D H
  have hc : Continuous f := continuousOn_univ.mp (by simpa only [univ_prod_univ] using hf.value)
  have hD : Continuous D := continuousOn_univ.mp (by simpa only [univ_prod_univ] using hf.first)
  have hH : Continuous H := continuousOn_univ.mp (by simpa only [univ_prod_univ] using hf.second)
  have h1 (a : ℝ × ℝ) (x : E) : HasFDerivAt (fun y => continuousCellAverage f (a,y))
      (continuousCellAverage D (a,x)) x :=
    hasFDerivAt_continuousCellAverage f D hc hD
      (fun t x => ((hf.spatial t (mem_univ t)).differentiable (by norm_num) x).hasFDerivAt)
      B (fun t x => (hB t x).1) a x
  have h2 (a : ℝ × ℝ) (x : E) : HasFDerivAt (fun y => continuousCellAverage D (a,y))
      (continuousCellAverage H (a,x)) x :=
    hasFDerivAt_continuousCellAverage D H hD hH
      (fun t x => (((hf.spatial t (mem_univ t)).fderiv_right (by norm_num : (1 : ℕ∞ω)+1 ≤ 2)).differentiable
        (by norm_num) x).hasFDerivAt)
      B (fun t x => (hB t x).2) a x
  have he1 (a : ℝ × ℝ) := funext (fun x => (h1 a x).fderiv)
  have he2 (a : ℝ × ℝ) : fderiv ℝ (fderiv ℝ (fun y => continuousCellAverage f (a,y))) =
      fun x => continuousCellAverage H (a,x) := by
    rw [he1 a]
    exact funext (fun x => (h2 a x).fderiv)
  have hAc := continuous_continuousCellAverage f hc
  have hAD := continuous_continuousCellAverage D hD
  have hAH := continuous_continuousCellAverage H hH
  refine ⟨⟨?_,hAc.continuousOn,?_,?_⟩,he1,he2⟩
  · intro a _
    rw [show (2 : ℕ∞ω) = 1+1 by norm_num,contDiff_succ_iff_fderiv,he1 a]
    refine ⟨fun x => (h1 a x).differentiableAt,by simp,?_⟩
    exact contDiff_one_iff_hasFDerivAt.mpr ⟨_,hAH.comp (continuous_const.prodMk continuous_id),h2 a⟩
  · exact hAD.continuousOn.congr (fun z _ => congrFun (he1 z.1) z.2)
  · exact hAH.continuousOn.congr (fun z _ => congrFun (he2 z.1) z.2)

end LSV
