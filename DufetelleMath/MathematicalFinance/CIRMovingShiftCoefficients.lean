/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingPricePath
import DufetelleMath.MathematicalFinance.CIRPriceBandScoreSmooth

/-! Translations of the physical price coefficients. Only the test
score requires the difference of the two band scores. -/
open MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff

set_option autoImplicit false
set_option Elab.async false
namespace DufetelleMath.MathematicalFinance

variable {a₀ a₁ r B : ℝ} (s : CIRMovingSurfaceAt a₀ a₁ r)
    (d : CIRMovingDriftAt B) (j h : ℝ)

noncomputable def CIRMovingSurfaceAt.priceShift : CIRMovingSurfaceAt a₀ a₁ r where
  a x := s.a (x+h)
  ρ x := s.ρ (x+h)
  positive := s.positive
  gap := s.gap
  measurable_a := s.measurable_a.comp (measurable_id.add_const h)
  measurable_ρ := s.measurable_ρ.comp (measurable_id.add_const h)
  bounds x := s.bounds (x+h)
  correlation x := s.correlation (x+h)

private theorem shifted_bound {b : ℝ → ℝ} (hb : ContDiff ℝ 1 b)
    (hm : ∀ x, |b x|+|deriv b x| ≤ B) (x : ℝ) :
    |b (x+h)| + |deriv (fun y => b (y+h)) x| ≤ B+2 := by
  have hd := ((hb.differentiable (by simp) (x+h)).hasDerivAt.comp x ((hasDerivAt_id' x).add_const h)).deriv
  have he : deriv (fun y => b (y+h)) x = deriv b (x+h) := by
    simpa only [Function.comp_def,mul_one] using hd
  rw [he]
  exact (hm _).trans (by linarith)

noncomputable def CIRMovingDriftAt.priceShift : CIRMovingDriftAt (B+2) where
  D x := d.D (x+h)
  c x := d.c (x+h)
  score x := d.score (x+h) + (cirPriceBandScore j x - cirPriceBandScore j (x+h))
  smooth_D := d.smooth_D.comp (contDiff_id.add contDiff_const)
  smooth_c := d.smooth_c.comp (contDiff_id.add contDiff_const)
  measurable_score := (d.measurable_score.comp (measurable_id.add_const h)).add
    ((contDiff_cirPriceBandScore j).continuous.measurable.sub
      ((contDiff_cirPriceBandScore j).continuous.measurable.comp (measurable_id.add_const h)))
  bound_D := shifted_bound h d.smooth_D d.bound_D
  bound_c := shifted_bound h d.smooth_c d.bound_c
  bound_score x := by
    have hu (z : ℝ) : |cirPriceBandScore j z| ≤ 1 := norm_cirPriceBandScore_le j z
    refine (abs_add_le _ _).trans (add_le_add (d.bound_score _) ?_)
    exact (abs_sub _ _).trans ((add_le_add (hu x) (hu (x+h))).trans_eq (by norm_num))

theorem hasCIRMovingPricePath_priceShift {ι : Type*} [TopologicalSpace ι]
    {a : ι → CIRMovingSurfaceAt a₀ a₁ r} {e : ι → CIRMovingDriftAt B}
    (hp : HasCIRMovingPricePath a e) :
    HasCIRMovingPricePath (fun t => (a t).priceShift h) (fun t => (e t).priceShift j h) := by
  refine ⟨fun x => hp.variance (x+h),fun x => hp.correlation (x+h),
    fun x => hp.drift (x+h),fun x => hp.transport (x+h),?_⟩
  intro t u
  funext x
  exact congrArg (· + (cirPriceBandScore j x - cirPriceBandScore j (x+h)))
    (congrFun (hp.score t u) (x+h))

end DufetelleMath.MathematicalFinance
