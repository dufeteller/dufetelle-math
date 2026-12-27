/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.PeriodicTestDescent
import LSV.CompactSpatialTestDescent
import Mathlib.Analysis.Calculus.MeanValue
import Foundations.Analysis.LpBoundedMultiplier

/-! Uniform translation estimates for smooth periodic coefficient fields. -/

open MeasureTheory Set LSV
open scoped ENNReal ContDiff NNReal BoundedContinuousFunction

namespace DufetelleMath.MathematicalFinance

/-- Uniform bounds on both coordinate derivatives bound the spatial
Lipschitz constant in the product norm. -/
theorem lipschitzWith_of_periodic_partial_bounds (f : ℝ × ℝ → ℝ) (hf : Differentiable ℝ f)
    (Bx By : ℝ≥0)
    (hx : ∀ z, ‖partialX f z‖ ≤ Bx) (hy : ∀ z, ‖partialY f z‖ ≤ By) :
    LipschitzWith (Bx+By) f := by
  apply lipschitzWith_of_nnnorm_fderiv_le hf
  intro z
  apply NNReal.coe_le_coe.mp
  apply ContinuousLinearMap.opNorm_le_bound _ (NNReal.coe_nonneg (Bx+By))
  intro w
  have hw : w = w.1 • ((1 : ℝ),(0 : ℝ)) + w.2 • ((0 : ℝ),(1 : ℝ)) := by
    ext <;> simp
  have he : fderiv ℝ f z w = w.1 * partialX f z + w.2 * partialY f z := by
    nth_rw 1 [hw]
    rw [map_add,map_smul,map_smul]
    rfl
  rw [he]
  calc
    _ ≤ ‖w.1 * partialX f z‖ + ‖w.2 * partialY f z‖ := norm_add_le _ _
    _ ≤ ‖w‖ * Bx + ‖w‖ * By := by
      simp only [norm_mul]
      exact add_le_add (mul_le_mul (norm_fst_le w) (hx z) (norm_nonneg _) (norm_nonneg w))
        (mul_le_mul (norm_snd_le w) (hy z) (norm_nonneg _) (norm_nonneg w))
    _ = _ := by rw [NNReal.coe_add]; ring

/-- Smooth periodic coefficients are globally Lipschitz in physical
coordinates, using the sup norms of their two descended derivatives. -/
theorem exists_lipschitzWith_of_smooth_periodic {Lx Ly : ℝ} (hLx : 0 < Lx) (hLy : 0 < Ly)
    (f : ℝ × ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (hp : PeriodicXY f Lx Ly) :
    ∃ B : ℝ≥0, LipschitzWith B f := by
  obtain ⟨g,hg⟩ := periodic_test_descends Lx Ly hLx hLy (partialX f) (smooth_partialX f hf).continuous
    (periodicXY_partialX f Lx Ly hf hp)
  obtain ⟨h,hh⟩ := periodic_test_descends Lx Ly hLx hLy (partialY f) (smooth_partialY f hf).continuous
    (periodicXY_partialY f Lx Ly hf hp)
  refine ⟨‖g‖₊+‖h‖₊,lipschitzWith_of_periodic_partial_bounds f (hf.differentiable (by simp))
    ‖g‖₊ ‖h‖₊ ?_ ?_⟩
  · intro z
    rw [← hg z]
    exact ContinuousMap.norm_coe_le_norm g _
  · intro z
    rw [← hh z]
    exact ContinuousMap.norm_coe_le_norm h _

/-- A uniform spatial Lipschitz bound gives a uniform coefficient bound
for the difference between a shift and the original field. -/
theorem norm_periodicCoefficient_add_shift_sub_le
    (f : ℝ × ℝ → ℝ) {B : ℝ≥0} (hf : LipschitzWith B f) (c z : ℝ × ℝ) :
    ‖f (z+c) - f z‖ ≤ B * ‖c‖ := by
  have h := hf.dist_le_mul (z+c) z
  simpa only [dist_eq_norm,add_sub_cancel_left] using h

noncomputable section

/-- Regard a continuous periodic coefficient as a bounded continuous function
on the covering plane. -/
theorem exists_bounded_periodic_coefficient {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (f : ℝ × ℝ → ℝ) (hf : Continuous f) (hp : PeriodicXY f x y) :
    ∃ g : (ℝ × ℝ) →ᵇ ℝ, (g : ℝ × ℝ → ℝ) = f := by
  obtain ⟨g,hg⟩ := periodic_test_descends x y hx hy f hf hp
  let B := ‖g‖
  have hb (z z' : ℝ × ℝ) : dist (f z) (f z') ≤ B+B := by
    rw [dist_eq_norm,← hg z,← hg z']
    exact (norm_sub_le _ _).trans (add_le_add
      (ContinuousMap.norm_coe_le_norm g _) (ContinuousMap.norm_coe_le_norm g _))
  exact ⟨BoundedContinuousFunction.mkOfBound ⟨f,hf⟩ (B+B) hb,rfl⟩

/-- Translation acts on the original uniform coefficient space. -/
def periodicCoefficientTranslate (c : ℝ × ℝ) :
    ((ℝ × ℝ) →ᵇ ℝ) →L[ℝ] ((ℝ × ℝ) →ᵇ ℝ) :=
  BoundedContinuousFunction.compContinuousCLM ℝ ℝ ⟨fun z => z+c, continuous_id.add continuous_const⟩

theorem periodicCoefficientTranslate_apply (c : ℝ × ℝ) (g : (ℝ × ℝ) →ᵇ ℝ) (z : ℝ × ℝ) :
    periodicCoefficientTranslate c g z = g (z+c) := rfl

/-- A coefficient's Lipschitz bound controls its translated difference
in the uniform norm. -/
theorem norm_periodicCoefficientTranslate_sub_le (c : ℝ × ℝ) (g : (ℝ × ℝ) →ᵇ ℝ)
    {B : ℝ≥0} (hg : LipschitzWith B g) :
    ‖periodicCoefficientTranslate c g - g‖ ≤ B * ‖c‖ := by
  apply (BoundedContinuousFunction.norm_le (by positivity)).mpr
  intro z
  change ‖g (z+c)-g z‖ ≤ _
  exact norm_periodicCoefficient_add_shift_sub_le g hg c z

/-- The same increment controls multiplication on the physical L² space. -/
theorem norm_periodicCoefficientTranslate_multiplier_sub_le {ν : Measure (ℝ × ℝ)}
    (c : ℝ × ℝ) (g : (ℝ × ℝ) →ᵇ ℝ) {B : ℝ≥0} (hg : LipschitzWith B g) :
    ‖Analysis.lpBoundedMultiplier (μ := ν) (p := 2) (periodicCoefficientTranslate c g) -
      Analysis.lpBoundedMultiplier (μ := ν) (p := 2) g‖ ≤ B * ‖c‖ :=
  (Analysis.norm_lpBoundedMultiplier_sub_le (μ := ν) (p := 2) (periodicCoefficientTranslate c g) g).trans
    (norm_periodicCoefficientTranslate_sub_le c g hg)

end

private theorem periodicXY_fract (f : ℝ × ℝ → ℝ) (hp : PeriodicXY f 1 1) (z : ℝ × ℝ) :
    f (Int.fract z.1,Int.fract z.2) = f z := by
  have hx := (hp.1 (Int.fract z.2)).sub_zsmul_eq ⌊z.1⌋ (x := z.1)
  have hy := (hp.2 z.1).sub_zsmul_eq ⌊z.2⌋ (x := z.2)
  simp only [zsmul_one] at hx hy
  exact hx.trans hy

/-- A jointly continuous compact family of periodic real fields has one
global supremum bound on the covering plane. -/
theorem exists_uniform_bound_of_periodic_continuous {P : Type*}
    [TopologicalSpace P] [CompactSpace P] (f : P → (ℝ × ℝ) → ℝ)
    (hf : Continuous (Function.uncurry f)) (hp : ∀ p, PeriodicXY (f p) 1 1) :
    ∃ B : ℝ≥0, ∀ p z, ‖f p z‖ ≤ B := by
  let K := (univ : Set P) ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
  have hK : IsCompact K := isCompact_univ.prod (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨b,hb⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  refine ⟨⟨max 0 b,le_max_left _ _⟩, fun p z => ?_⟩
  have h (x : ℝ) : Int.fract x ∈ Icc (0 : ℝ) 1 :=
    ⟨Int.fract_nonneg x,(Int.fract_lt_one x).le⟩
  have hb' : ‖f p (Int.fract z.1,Int.fract z.2)‖ ≤ b :=
    hb (p,(Int.fract z.1,Int.fract z.2)) ⟨mem_univ p,h z.1,h z.2⟩
  rw [periodicXY_fract (f p) (hp p) z] at hb'
  exact hb'.trans (le_max_right _ _)

/-- Joint continuity of the two spatial derivatives gives a common
spatial Lipschitz constant for the entire compact family. -/
theorem exists_uniform_lipschitzWith_of_smooth_periodic {P : Type*}
    [TopologicalSpace P] [CompactSpace P] (f : P → (ℝ × ℝ) → ℝ)
    (hf : ∀ p, ContDiff ℝ ∞ (f p)) (hp : ∀ p, PeriodicXY (f p) 1 1)
    (hx : Continuous (fun w : P × (ℝ × ℝ) => partialX (f w.1) w.2))
    (hy : Continuous (fun w : P × (ℝ × ℝ) => partialY (f w.1) w.2)) :
    ∃ B : ℝ≥0, ∀ p, LipschitzWith B (f p) := by
  obtain ⟨Bx,hBx⟩ := exists_uniform_bound_of_periodic_continuous (fun p => partialX (f p)) hx
    (fun p => periodicXY_partialX _ _ _ (hf p) (hp p))
  obtain ⟨By,hBy⟩ := exists_uniform_bound_of_periodic_continuous (fun p => partialY (f p)) hy
    (fun p => periodicXY_partialY _ _ _ (hf p) (hp p))
  exact ⟨Bx + By,fun p => lipschitzWith_of_periodic_partial_bounds (f p)
    ((hf p).differentiable (by simp)) Bx By (hBx p) (hBy p)⟩

end DufetelleMath.MathematicalFinance
