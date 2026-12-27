/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.Horizontal
import LSV.Interval.SpatialDerivatives

/-!
# A compact perturbation of a constant for ambient tests

At a fixed positive time, apply the scalar equation to the deviation.
Both price derivatives are conditional averages under the actual Gibbs law.
-/

open MeasureTheory Set Real Filter
open LSV.Interval (testDx testDx_spec testDx_exp testDxx_exp projectTest exponentialTest
  projectTest_derivative projectTest_smooth projectTest_compact)
open scoped ContDiff
open LSV.Interval (Point SectionDerivative)
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace LSV.Calibration.V5
noncomputable section

variable {d : Data} {P : Potential d} {D : Directions d} {ι : Type} [Fintype ι]


def spatial (φ : ι → smoothCompactTests) (v : ι → ℝ) (s : ℝ) : smoothCompactTests :=
  ∑ i, (v i / s) • φ i

theorem spatial_apply (φ : ι → smoothCompactTests) (v : ι → ℝ) (s : ℝ) (z : ℝ × ℝ) :
    spatial φ v s z = (∑ i, v i * φ i z) / s := by
  change smoothTestValue (spatial φ v s) z = _
  rw [spatial,map_sum,Finset.sum_apply,Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul,Pi.smul_apply,smul_eq_mul,div_mul_eq_mul_div]
  rfl

theorem spatial_dx (φ : ι → smoothCompactTests) (v : ι → ℝ) (s : ℝ) (z : ℝ × ℝ) :
    testDx (spatial φ v s) z = spatial (dx ∘ φ) v s z := by
  have he := testDx_spec (spatial φ v s) z.1 z.2
  simp_rw [spatial_apply] at he
  have hh := HasDerivAt.fun_sum (u := Finset.univ)
    (fun i _ => (testDx_spec (φ i) z.1 z.2).const_mul (v i))
  rw [spatial_apply]
  exact he.unique (hh.div_const s)

namespace Stage
variable (A : Stage P ι) (φ : ι → smoothCompactTests)
  (hφ : A.test = fun i => boundedTest (φ i))
  (v : ι → ℝ)

def input (v : ι → ℝ) (x : ℝ) : Inputs d ι := (⟨A.t,A.ht⟩,v,x)
def scale := A.t^2

def relativePartition (x : ℝ) := A.partition v x / A.partition 0 0

theorem relative_positive (x : ℝ) : 0 < A.relativePartition v x :=
  div_pos (A.partition_pos _ _) (A.partition_pos _ _)

include hφ in
theorem relative_average (x : ℝ) (h : ℝ → ℝ) :
    (∫ y, exp (spatial φ v A.scale (x,y)) * h y ∂A.law (A.input 0 0)) =
      A.relativePartition v x * ∫ y, h y ∂A.law (A.input v x) := by
  rw [A.law_average,A.law_average,← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  have h₀ : A.exponent 0 0 y + spatial φ v A.scale (x,y) = A.exponent v x y := by
    simp only [exponent,hφ,Pi.zero_apply,zero_mul,Finset.sum_const_zero,spatial_apply,scale]
    change (0 - A.L * P.U (A.t,y)) / A.t^2 + (∑ i, v i * φ i (x,y)) / A.t^2 =
      ((∑ i, v i * φ i (x,y)) - A.L * P.U (A.t,y)) / A.t^2
    ring
  change exp (A.exponent 0 0 y) / A.partition 0 0 * (exp (spatial φ v A.scale (x,y)) * h y) =
    A.partition v x / A.partition 0 0 * (exp (A.exponent v x y) / A.partition v x * h y)
  rw [← mul_assoc,div_mul_eq_mul_div,← exp_add,h₀]
  have h₁ := A.partition_pos v x
  have h₂ := A.partition_pos 0 0
  field_simp

include hφ in
theorem relative_formula (x : ℝ) :
    A.relativePartition v x =
      projectTest (A.law (A.input 0 0)) (exponentialTest (spatial φ v A.scale)) x + 1 := by
  let f := exponentialTest (spatial φ v A.scale)
  let m := A.law (A.input 0 0)
  have he := A.relative_average φ hφ v x (fun _ => 1)
  simp only [mul_one,integral_const,probReal_univ,one_smul] at he
  have hi := Interval.test_integrable m f x
  have hh : projectTest m f x + 1 = ∫ y, f (x,y) + 1 ∂m := by
    rw [integral_add hi (integrable_const _),integral_const,probReal_univ,one_smul]
    rfl
  change _ = projectTest m f x + 1
  rw [hh,← he]
  exact integral_congr_ae (ae_of_all _ fun y => (sub_add_cancel _ _).symm)

def deviation (x : ℝ) := A.psi v x - A.psi 0 0

theorem deviation_formula (x : ℝ) :
    A.deviation v x = A.scale * log (A.relativePartition v x) := by
  rw [relativePartition,log_div (A.partition_pos v x).ne' (A.partition_pos 0 0).ne',mul_sub]
  rfl

include hφ in
theorem spatial_test :
    ContDiff ℝ ∞ (A.deviation v) ∧ HasCompactSupport (A.deviation v) := by
  let f := exponentialTest (spatial φ v A.scale)
  let g := projectTest (A.law (A.input 0 0)) f
  have he : A.relativePartition v = fun x => g x + 1 := funext (A.relative_formula φ hφ v)
  have hc : ContDiff ℝ ∞ (A.relativePartition v) := by
    rw [he]
    exact (projectTest_smooth _ _).add contDiff_const
  have hh : A.deviation v = fun x => A.scale * log (A.relativePartition v x) :=
    funext (A.deviation_formula v)
  rw [hh]
  refine ⟨contDiff_const.mul (hc.log (fun x => (A.relative_positive v x).ne')),?_⟩
  rw [he]
  exact (projectTest_compact (A.law (A.input 0 0)) f).comp_left
    (g := fun u => A.scale * log (u+1)) (by simp)

def firstMean (x : ℝ) :=
  ∫ y, testDx (spatial φ v A.scale) (x,y) ∂(A.law (A.input v x))

def secondMean (x : ℝ) :=
  let f := spatial φ v A.scale
  ∫ y, testDx (testDx f) (x,y) + (testDx f (x,y))^2 ∂(A.law (A.input v x))

include hφ in
theorem relative_dx (x : ℝ) :
    HasDerivAt (A.relativePartition v)
      (A.relativePartition v x * A.firstMean φ v x) x := by
  let f := exponentialTest (spatial φ v A.scale)
  have he : projectTest (A.law (A.input 0 0)) (testDx f) x =
      A.relativePartition v x * A.firstMean φ v x := by
    simp only [projectTest,f,testDx_exp]
    exact A.relative_average φ hφ v x _
  have hh := (projectTest_derivative (A.law (A.input 0 0)) f x).add_const 1
  rw [he] at hh
  exact hh.congr_of_eventuallyEq (Eventually.of_forall (A.relative_formula φ hφ v))

include hφ in
theorem relative_dxx (x : ℝ) :
    HasDerivAt (deriv (A.relativePartition v))
      (A.relativePartition v x * A.secondMean φ v x) x := by
  let f := exponentialTest (spatial φ v A.scale)
  have he : projectTest (A.law (A.input 0 0)) (testDx (testDx f)) x =
      A.relativePartition v x * A.secondMean φ v x := by
    simp only [projectTest,f,testDxx_exp]
    exact A.relative_average φ hφ v x _
  have hh := projectTest_derivative (A.law (A.input 0 0)) (testDx f) x
  rw [he] at hh
  apply hh.congr_of_eventuallyEq
  apply Eventually.of_forall
  intro u
  rw [show A.relativePartition v =
    fun x => projectTest (A.law (A.input 0 0)) f x + 1 from funext (A.relative_formula φ hφ v)]
  exact ((projectTest_derivative _ _ _).add_const _).deriv

include hφ in
theorem spatial_dx (x : ℝ) :
    deriv (A.deviation v) x = A.scale * A.firstMean φ v x := by
  have hp := A.relative_positive v x
  have he := ((A.relative_dx φ hφ v x).log hp.ne').const_mul A.scale
  rw [mul_div_cancel_left₀ _ hp.ne'] at he
  exact (he.congr_of_eventuallyEq (Eventually.of_forall (A.deviation_formula v))).deriv

include hφ in
theorem spatial_dxx (x : ℝ) :
    deriv (deriv (A.deviation v)) x =
      A.scale * (A.secondMean φ v x - (A.firstMean φ v x)^2) := by
  have hp := A.relative_positive v x
  have h₁ := A.relative_dx φ hφ v x
  have h₂ := A.relative_dxx φ hφ v x
  have he : deriv (A.deviation v) =
      fun u => A.scale * ((deriv (A.relativePartition v) / A.relativePartition v) u) := by
    funext u
    rw [A.spatial_dx φ hφ,Pi.div_apply,(A.relative_dx φ hφ v u).deriv,
      mul_div_cancel_left₀ _ (A.relative_positive v u).ne']
  rw [he,((h₂.div h₁ hp.ne').const_mul A.scale).deriv,h₁.deriv]
  field_simp

end Stage
end
end LSV.Calibration.V5
