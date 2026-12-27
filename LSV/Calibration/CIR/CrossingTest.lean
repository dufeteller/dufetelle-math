/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.CrossingBudget

/-!
# Calculus of spatial test functions and the scalar logarithmic cutoff
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open Flux (radius radius_pos radius_le radius_limit)
namespace Truncated
variable {ν b r t x y α d p : ℝ} {k : ℕ}

open V5.Parabolic (Field Pt)
open LSV.Interval (SectionDerivative)
open scoped ContDiff


structure Test where
  value : Field
  dx : Field
  measurable : Measurable value
  slope : Measurable dx

namespace Test
variable (f g : Test) {T : ℝ}

def Good (f : Test) (T : ℝ) : Prop :=
  ∀ᵐ t ∂Fisher.times T, SectionDerivative univ
    (fun x => f.value (t,x)) (fun x => f.dx (t,x))

def sub : Test := ⟨fun z => f.value z-g.value z, fun z => f.dx z-g.dx z,
  f.measurable.sub g.measurable, f.slope.sub g.slope⟩

def mul : Test := ⟨fun z => f.value z*g.value z,
  fun z => f.dx z*g.value z+f.value z*g.dx z, f.measurable.mul g.measurable,
  (f.slope.mul g.measurable).add (f.measurable.mul g.slope)⟩

def constant (c : ℝ) : Test := ⟨fun _ => c, fun _ => 0, measurable_const, measurable_const⟩

def apply (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) : Test :=
  ⟨fun z => φ (f.value z), fun z => deriv φ (f.value z) * f.dx z,
   hφ.continuous.measurable.comp f.measurable,
   ((measurable_deriv _).comp f.measurable).mul f.slope⟩

variable {f g}

theorem Good.sub (hf : f.Good T) (hg : g.Good T) : (f.sub g).Good T :=
  (hf.and hg).mono fun _ h => h.1.sub h.2

theorem Good.mul (hf : f.Good T) (hg : g.Good T) : (f.mul g).Good T :=
  (hf.and hg).mono fun _ h => h.1.mul h.2

theorem good_const (c : ℝ) : (constant c).Good T :=
  ae_of_all _ fun _ => .smooth_line contDiff_const fun _ => hasDerivAt_const _ _

theorem Good.apply (hf : f.Good T) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    (f.apply φ hφ).Good T := by
  filter_upwards [hf] with t ht
  obtain ⟨u,hu,_,ha,hb⟩ := ht.line
  simp only [SectionDerivative,Measure.restrict_univ,mem_univ,forall_const]
  refine ⟨φ ∘ u,hu.mono (fun x hx => congrArg φ hx),fun a b => ?_,?_⟩
  · obtain ⟨K,hK⟩ := (ha a b).exists_bound
    obtain ⟨M,hM⟩ := (show ContDiff ℝ 1 φ from hφ.of_le (by simp)).contDiffOn.exists_lipschitzOnWith
      one_ne_zero (convex_Icc (-K) K) isCompact_Icc
    exact hM.comp_absolutelyContinuousOnInterval
      (fun x hx => abs_le.mp (hK x hx)) (ha a b)
  filter_upwards [hb,hu] with x hx he
  change HasDerivAt (φ ∘ u) (deriv φ (f.value (t,x)) * f.dx (t,x)) x
  rw [← he]
  exact ((hφ.differentiable (by simp) (u x)).hasDerivAt.comp x hx)

end Test

def clip := Bin.shape true

theorem clip_smooth : ContDiff ℝ ∞ clip := Bin.shape_smooth true

theorem clip_range (x : ℝ) : clip x ∈ Icc (0:ℝ) 1 := by
  simp only [clip,Bin.shape,ite_true,Bin.step]
  exact ⟨sub_nonneg.mpr (smoothTransition.le_one _),sub_le_self _ (smoothTransition.nonneg _)⟩

theorem clip_low (hx : x < 0) : clip x = 1 ∧ deriv clip x = 0 := by
  have he : clip =ᶠ[𝓝 x] fun _ => 1 := by
    filter_upwards [gt_mem_nhds hx] with y hy
    simp [clip,Bin.shape,Bin.step_left hy.le]
  exact ⟨he.eq_of_nhds,(Bin.constant_derivatives he).1⟩

theorem clip_high (hx : log 2 < x) : clip x = 0 ∧ deriv clip x = 0 := by
  have he : clip =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [lt_mem_nhds hx] with y hy
    exact Bin.right _ hy.le
  exact ⟨he.eq_of_nhds,(Bin.constant_derivatives he).1⟩

theorem clip_deriv (x : ℝ) : |deriv clip x| ≤ Bin.K := (Bin.shape_uniform true _).2.1

end Truncated
end
end LSV.Calibration.CIR
