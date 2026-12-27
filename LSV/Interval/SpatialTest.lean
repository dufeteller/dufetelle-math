/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.GeneratorTests
import LSV.Interval.ParameterDerivative

/-!
# Projection of smooth compact tests in the price variable

At fixed time the reference factor law may be arbitrary. Every
differentiation is dominated by the uniform bound on the next compact
test, with no derivative of that law and no price moments.
-/

open MeasureTheory Set Real Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

def testDx (f : smoothCompactTests) : smoothCompactTests :=
  ⟨smoothTestDerivative (1,0) f,(f.property.1.fderiv_right (by simp)).clm_apply contDiff_const,
    f.property.2.fderiv_apply ℝ (1,0)⟩

theorem testDx_spec (f : smoothCompactTests) (x y : ℝ) :
    HasDerivAt (fun v => f (v,y)) (testDx f (x,y)) x := by
  have hh := (hasDerivAt_id' x).prodMk (hasDerivAt_const x y)
  exact (f.property.1.differentiable (by simp) (x,y)).hasFDerivAt.comp_hasDerivAt x hh

variable (μ : Measure ℝ) [IsFiniteMeasure μ]

def projectTest (f : smoothCompactTests) (x : ℝ) := ∫ y, f (x,y) ∂μ

theorem test_integrable (f : smoothCompactTests) (x : ℝ) :
    Integrable (fun y => f (x,y)) μ := by
  obtain ⟨C,h⟩ := f.property.2.exists_bound_of_continuous f.property.1.continuous
  exact Integrable.of_bound (f.property.1.continuous.comp
    (continuous_const.prodMk continuous_id)).aestronglyMeasurable C (ae_of_all _ fun y => h (x,y))

theorem projectTest_derivative (f : smoothCompactTests) (x : ℝ) :
    HasDerivAt (projectTest μ f) (projectTest μ (testDx f) x) x := by
  obtain ⟨C,h⟩ := (testDx f).property.2.exists_bound_of_continuous
    (testDx f).property.1.continuous
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun u y => f (u,y)) (F' := fun u y => testDx f (u,y))
    (bound := fun _ => C) univ_mem
    (Eventually.of_forall fun u => (test_integrable μ f u).aestronglyMeasurable)
    (test_integrable μ f x) (test_integrable μ (testDx f) x).aestronglyMeasurable
    (ae_of_all _ fun y u _ => h (u,y)) (integrable_const _)
    (ae_of_all _ fun y u _ => testDx_spec f u y)).2

theorem projectTest_smooth (f : smoothCompactTests) :
    ContDiff ℝ ∞ (projectTest μ f) := by
  apply contDiff_infty.mpr
  intro n
  induction n generalizing f with
  | zero =>
    simp only [Nat.cast_zero,contDiff_zero]
    exact continuous_iff_continuousAt.mpr fun x => (projectTest_derivative μ f x).continuousAt
  | succ n ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_deriv]
    refine ⟨fun x => (projectTest_derivative μ f x).differentiableAt,by simp,?_⟩
    rw [show deriv (projectTest μ f) = projectTest μ (testDx f) from
      funext fun x => (projectTest_derivative μ f x).deriv]
    exact ih _

omit [IsFiniteMeasure μ] in
theorem projectTest_compact (f : smoothCompactTests) : HasCompactSupport (projectTest μ f) := by
  apply HasCompactSupport.of_support_subset_isCompact
    (IsCompact.image f.property.2 continuous_fst)
  intro x hx
  by_contra hn
  have he (y : ℝ) : f (x,y) = 0 := by
    by_contra h
    exact hn ⟨(x,y),subset_tsupport _ h,rfl⟩
  apply hx
  simp only [projectTest,he,integral_zero]

end
end LSV.Interval
