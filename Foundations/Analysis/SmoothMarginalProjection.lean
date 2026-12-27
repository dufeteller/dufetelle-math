/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Tactic

/-! Smooth spatial marginal projection in a finite factor measure. -/

open Filter MeasureTheory Set
open scoped ContDiff Topology

set_option autoImplicit false

namespace DufetelleMath.Analysis

private noncomputable def priceDerivative (u : (ℝ × ℝ) → ℝ) (z : ℝ × ℝ) : ℝ :=
  fderiv ℝ u z (1,0)

private theorem priceDerivative_smooth {u : (ℝ × ℝ) → ℝ} (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (priceDerivative u) :=
  (hu.fderiv_right (by simp)).clm_apply contDiff_const

private theorem marginal_hasDerivAt (μ : Measure ℝ) [IsFiniteMeasure μ]
    {u : (ℝ × ℝ) → ℝ} (hu : ContDiff ℝ ∞ u) (hs : HasCompactSupport u) (x : ℝ) :
    HasDerivAt (fun t => ∫ y, u (t,y) ∂μ) (∫ y, priceDerivative u (x,y) ∂μ) x := by
  obtain ⟨C, -, hC⟩ := hs.exists_bound_iteratedFDeriv hu 1
  have hCont (t : ℝ) : Continuous (fun y => u (t,y)) := hu.continuous.comp (continuous_const.prodMk continuous_id)
  have hContD : Continuous (fun y => priceDerivative u (x,y)) :=
    (priceDerivative_smooth hu).continuous.comp (continuous_const.prodMk continuous_id)
  have hU : Integrable (fun y => u (x,y)) μ := (integrable_const C).mono'
    (hCont x).aestronglyMeasurable (ae_of_all _ fun y => by
      simpa only [norm_iteratedFDeriv_zero] using hC 0 zero_le_one (x,y))
  have hB (z : ℝ × ℝ) : ‖priceDerivative u z‖ ≤ C := by
    have h : ‖fderiv ℝ u z‖ ≤ C := by simpa only [norm_iteratedFDeriv_one] using hC 1 le_rfl z
    exact (ContinuousLinearMap.le_opNorm _ _).trans (by simpa [Prod.norm_def] using h)
  have hDeriv (x y : ℝ) : HasDerivAt (fun t => u (t,y)) (priceDerivative u (x,y)) x := by
    have hP : HasDerivAt (fun t : ℝ => (t,y)) (1,0) x :=
      (hasDerivAt_id x).prodMk (hasDerivAt_const x y)
    exact ((hu.differentiable (by simp) (x,y)).hasFDerivAt.comp_hasDerivAt x hP)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := univ) univ_mem
    (Eventually.of_forall fun t => (hCont t).aestronglyMeasurable) hU hContD.aestronglyMeasurable
    (ae_of_all _ fun y t _ => hB (t,y)) (integrable_const C)
    (ae_of_all _ fun y t _ => hDeriv t y)).2

/-- The projection onto price of a smooth compactly supported function
is smooth and compactly supported. Its derivative is the projection of
the actual price derivative. -/
theorem smooth_compactSupport_marginal_projection (μ : Measure ℝ) [IsFiniteMeasure μ]
    {u : (ℝ × ℝ) → ℝ} (hu : ContDiff ℝ ∞ u) (hs : HasCompactSupport u) :
    ContDiff ℝ ∞ (fun x => ∫ y, u (x,y) ∂μ) ∧
      HasCompactSupport (fun x => ∫ y, u (x,y) ∂μ) ∧
      ∀ x, deriv (fun t => ∫ y, u (t,y) ∂μ) x = ∫ y, fderiv ℝ u (x,y) (1,0) ∂μ := by
  have hsupp : tsupport (fun x => ∫ y, u (x,y) ∂μ) ⊆ Prod.fst '' tsupport u := by
    apply closure_minimal _ (hs.image continuous_fst).isClosed
    intro x hx
    by_contra hn
    have hh (y : ℝ) : u (x,y) = 0 := image_eq_zero_of_notMem_tsupport
      (fun hy => hn ⟨(x,y), hy, rfl⟩)
    exact hx (by simp [hh])
  refine ⟨?_, (hs.image continuous_fst).of_isClosed_subset (isClosed_tsupport _) hsupp,
    fun x => (marginal_hasDerivAt μ hu hs x).deriv⟩
  clear hsupp
  rw [contDiff_infty]
  intro n
  induction n generalizing u with
  | zero =>
    exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun x => (marginal_hasDerivAt μ hu hs x).continuousAt)
  | succ n ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_deriv]
    refine ⟨fun x => (marginal_hasDerivAt μ hu hs x).differentiableAt, by simp, ?_⟩
    have h := ih (priceDerivative_smooth hu) (hs.fderiv_apply (𝕜 := ℝ) (1,0))
    have he : deriv (fun x => ∫ y, u (x,y) ∂μ) = fun x => ∫ y, priceDerivative u (x,y) ∂μ :=
      funext fun x => (marginal_hasDerivAt μ hu hs x).deriv
    rwa [he]

end DufetelleMath.Analysis
