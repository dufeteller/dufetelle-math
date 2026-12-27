/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.ScalarConstruction
import LSV.OriginalConstructedScalarScores

/-!
# Scalar score tests on the physical price line

We use compact smooth functions as a linear space. A bound on the
distributional derivative is measured in the conjugate norm for the
price probability measure, not for unweighted Lebesgue measure.
-/

open MeasureTheory Set Real Filter
open scoped Topology ContDiff BoundedContinuousFunction
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

def lineTests : Submodule ℝ (ℝ → ℝ) where
  carrier := {f | ContDiff ℝ ∞ f ∧ HasCompactSupport f}
  add_mem' := fun hf hg => ⟨hf.1.add hg.1,hf.2.add hg.2⟩
  zero_mem' := ⟨contDiff_const,HasCompactSupport.zero⟩
  smul_mem' := fun c _ hf => ⟨contDiff_const.smul hf.1,hf.2.smul_left (f := fun _ => c)⟩

namespace LineTest
def diff : lineTests →ₗ[ℝ] (ℝ → ℝ) where
  toFun := fun f => deriv (f : ℝ → ℝ)
  map_add' := by
    intro f g
    funext x
    exact deriv_add (f.property.1.differentiable (by simp) x)
      (g.property.1.differentiable (by simp) x)
  map_smul' := by
    intro c f
    funext x
    exact deriv_const_mul c (f.property.1.differentiable (by simp) x)

theorem continuous (f : lineTests) : Continuous (f : ℝ → ℝ) := f.property.1.continuous

theorem continuous_diff (f : lineTests) : Continuous (diff f) :=
  f.property.1.continuous_deriv (by simp)

theorem bound (f : lineTests) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |f.val x| ≤ C := by
  obtain ⟨C,hC⟩ := f.property.2.exists_bound_of_continuous (continuous f)
  exact ⟨C,(norm_nonneg _).trans (hC 0),fun x => hC x⟩

theorem mem (m : Measure ℝ) [IsFiniteMeasure m] (s : ℝ) (f : lineTests) :
    MemLp (f : ℝ → ℝ) (ENNReal.ofReal s) m := by
  obtain ⟨C,_,hC⟩ := bound f
  exact MemLp.of_bound (continuous f).aestronglyMeasurable C (ae_of_all _ hC)

def boundedDiff (f : lineTests) : ℝ →ᵇ ℝ := by
  let h := f.property.2.deriv.exists_bound_of_continuous (continuous_diff f)
  exact BoundedContinuousFunction.ofNormedAddCommGroup _ (continuous_diff f) h.choose h.choose_spec

def power (f : lineTests) {s : ℝ} (hs : 0 < s) : ℝ →ᵇ ℝ := by
  have hc : Continuous (fun x => |f.val x|^s) :=
    (continuous f).abs.rpow_const (fun _ => Or.inr hs.le)
  let C := (bound f).choose
  have hC := (bound f).choose_spec.2
  refine BoundedContinuousFunction.ofNormedAddCommGroup _ hc (C^s) fun x => ?_
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  exact Real.rpow_le_rpow (abs_nonneg _) (hC _) hs.le

end LineTest

def ScoreBound (ν : ProbabilityMeasure ℝ) (r s E : ℝ) : Prop :=
  ∀ f : lineTests, |∫ x, LineTest.diff f x ∂(ν : Measure ℝ)| ≤
    E^(1/r) * (∫ x, |f.val x|^s ∂(ν : Measure ℝ))^(1/s)

theorem ScoreBound.of_limit {Q : ℕ → ProbabilityMeasure ℝ} {ν : ProbabilityMeasure ℝ}
    {r s E : ℝ} (hs : 0 < s)
    (hl : ∀ F : ℝ →ᵇ ℝ, Tendsto (fun n => ∫ x, F x ∂(Q n : Measure ℝ))
      atTop (𝓝 (∫ x, F x ∂(ν : Measure ℝ))))
    (h : ∀ f : lineTests, ∀ᶠ n in atTop, |∫ x, LineTest.diff f x ∂(Q n : Measure ℝ)| ≤
      E^(1/r) * (∫ x, |f.val x|^s ∂(Q n : Measure ℝ))^(1/s)) :
    ScoreBound ν r s E := by
  intro f
  have hn := (hl (LineTest.power f hs)).rpow_const (p := 1/s) (Or.inr (by positivity))
  exact le_of_tendsto_of_tendsto (hl (LineTest.boundedDiff f)).abs (hn.const_mul (E^(1/r))) (h f)

end
end LSV.Interval
