/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Topology.ContinuousMap.Compact

/-! Finite-order scalar composition on spaces of continuous paths. -/

open Filter Set
open scoped ContDiff Topology

set_option autoImplicit false

namespace DufetelleMath.Analysis

/-- Composition with a continuous scalar function on continuous paths. -/
def scalarPathComposition {I : Type*} [TopologicalSpace I]
    (a : ℝ → ℝ) (ha : Continuous a) (x : C(I,ℝ)) : C(I,ℝ) :=
  ⟨fun t => a (x t),ha.comp x.continuous⟩

@[simp]
theorem scalarPathComposition_apply {I : Type*} [TopologicalSpace I]
    (a : ℝ → ℝ) (ha : Continuous a) (x : C(I,ℝ)) (t : I) :
    scalarPathComposition a ha x t = a (x t) := rfl

/-- Pointwise scalar differentiation lifts to the uniform norm on continuous
paths over a compact space. -/
theorem hasFDerivAt_scalarPathComposition {I : Type*} [TopologicalSpace I] [CompactSpace I]
    {a a' : ℝ → ℝ} (ha : Continuous a) (ha' : Continuous a')
    (hD : ∀ s, HasDerivAt a (a' s) s) (x : C(I,ℝ)) :
    HasFDerivAt (scalarPathComposition a ha)
      (ContinuousLinearMap.mul ℝ C(I,ℝ) (scalarPathComposition a' ha' x)) x := by
  rw [hasFDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro ε hε
  let M := ‖x‖+1
  have hUC := isCompact_Icc.uniformContinuousOn_of_continuous (s := Icc (-M) M) ha'.continuousOn
  obtain ⟨δ,hδ,hMod⟩ := Metric.uniformContinuousOn_iff.mp hUC ε hε
  have hsmall : ∀ᶠ y : C(I,ℝ) in 𝓝 x, ‖y-x‖ < min 1 δ := by
    have hB := Metric.ball_mem_nhds x (lt_min zero_lt_one hδ)
    filter_upwards [hB] with y hy
    simpa only [Metric.mem_ball,dist_eq_norm] using hy
  filter_upwards [hsmall] with y hy
  apply (ContinuousMap.norm_le _ (mul_nonneg hε.le (norm_nonneg _))).mpr
  intro t
  have hxB : |x t| ≤ ‖x‖ := x.norm_coe_le_norm t
  have hyB : |y t-x t| ≤ ‖y-x‖ := (y-x).norm_coe_le_norm t
  have hyt : |y t| ≤ M := by
    have hA : |y t| ≤ |y t-x t|+|x t| := by
      simpa only [sub_add_cancel] using abs_add_le (y t-x t) (x t)
    have hB := hy.trans_le (min_le_left 1 δ)
    dsimp only [M]
    linarith only [hA,hyB,hxB,hB]
  have hxt : x t ∈ Icc (-M) M := abs_le.mp (hxB.trans (le_add_of_nonneg_right zero_le_one))
  have hyM : y t ∈ Icc (-M) M := abs_le.mp hyt
  let g := fun s => a s-a' (x t)*s
  have hg (s : ℝ) : HasDerivAt g (a' s-a' (x t)) s :=
    (hD s).sub (by simpa only [id_eq,mul_one] using ((hasDerivAt_id s).const_mul (a' (x t))))
  have hConv : Convex ℝ (uIcc (x t) (y t)) := convex_Icc _ _
  have hDer (s : ℝ) (hs : s ∈ uIcc (x t) (y t)) : ‖a' s-a' (x t)‖ ≤ ε := by
    have hI := uIcc_subset_Icc hxt hyM hs
    have hD' : dist s (x t) ≤ dist (y t) (x t) := by
      rw [Real.dist_eq,Real.dist_eq]
      rw [mem_uIcc] at hs
      rcases hs with hs | hs
      · rw [abs_of_nonneg (sub_nonneg.mpr hs.1),
          abs_of_nonneg (sub_nonneg.mpr (hs.1.trans hs.2))]
        linarith only [hs.2]
      · rw [abs_of_nonpos (sub_nonpos.mpr hs.2),
          abs_of_nonpos (sub_nonpos.mpr (hs.1.trans hs.2))]
        linarith only [hs.1]
    have hdist : dist (y t) (x t) < δ :=
      (show dist (y t) (x t) ≤ ‖y-x‖ by simpa only [Real.dist_eq] using hyB).trans_lt
        (hy.trans_le (min_le_right 1 δ))
    simpa only [Real.dist_eq,Real.norm_eq_abs] using (hMod s hI (x t) hxt (hD'.trans_lt hdist)).le
  have hLip := hConv.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ => (hg s).hasDerivWithinAt) hDer left_mem_uIcc right_mem_uIcc
  change |a (y t)-a (x t)-a' (x t)*(y t-x t)| ≤ ε*‖y-x‖
  calc
    _ = ‖g (y t)-g (x t)‖ := by rw [Real.norm_eq_abs]; congr 1; dsimp only [g]; ring
    _ ≤ ε*‖y t-x t‖ := hLip
    _ ≤ _ := mul_le_mul_of_nonneg_left hyB hε.le

/-- A scalar map of any finite differentiability order acts with the same
order on continuous paths over a compact space. -/
theorem contDiff_scalarPathComposition {I : Type*} [TopologicalSpace I] [CompactSpace I]
    (n : ℕ) {a : ℝ → ℝ} (ha : ContDiff ℝ n a) :
    ContDiff ℝ n (scalarPathComposition (I := I) a ha.continuous) := by
  induction n generalizing a with
  | zero =>
    exact contDiff_zero.mpr
      (ContinuousMap.continuous_postcomp (⟨a,ha.continuous⟩ : C(ℝ,ℝ)))
  | succ n ih =>
    have hs : ContDiff ℝ ((n : ℕ∞ω)+1) a := by simpa only [Nat.cast_succ] using ha
    have ha' : ContDiff ℝ n (deriv a) := hs.deriv'
    have hD (s : ℝ) : HasDerivAt a (deriv a s) s :=
      ((hs.differentiable (by simp)) s).hasDerivAt
    have hF (x : C(I,ℝ)) :=
      hasFDerivAt_scalarPathComposition ha.continuous ha'.continuous hD x
    have hDeriv : (fderiv ℝ (scalarPathComposition (I := I) a ha.continuous)) =
        fun x => ContinuousLinearMap.mul ℝ C(I,ℝ) (scalarPathComposition (I := I) (deriv a) ha'.continuous x) :=
      funext (fun x => (hF x).fderiv)
    have hR : ContDiff ℝ ((n : ℕ∞ω)+1) (scalarPathComposition (I := I) a ha.continuous) := by
      apply contDiff_succ_iff_fderiv.mpr
      refine ⟨fun x => (hF x).differentiableAt, by simp, ?_⟩
      rw [hDeriv]
      exact (ContinuousLinearMap.contDiff (E := C(I,ℝ)) (F := C(I,ℝ) →L[ℝ] C(I,ℝ))
        (ContinuousLinearMap.mul ℝ C(I,ℝ))).comp (ih ha')
    simpa only [Nat.cast_succ] using hR

end DufetelleMath.Analysis
