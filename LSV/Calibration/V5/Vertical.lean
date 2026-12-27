/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.WeightedFibre
import LSV.Calibration.V5.Generator

/-!
# Vertical score of the smooth finite family

The derivatives are taken on the open interval. The tests themselves
may have nonzero trace at a finite endpoint.
-/

open MeasureTheory Set Real
open LSV.Interval (Point SectionDerivative)
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace LSV.Calibration.V5
noncomputable section

variable {d : Data} {P : Potential d} {D : Directions d} {ι : Type} [Fintype ι]

variable (φ : ι → smoothCompactTests)

def trialSum (z : Inputs d ι) (y : ℝ) :=
  ∑ i, z.2.1 i * (φ i) (z.2.2,y)

theorem grade_trial (z : Inputs d ι) (P : Potential d) :
    Grade P z.1 0 (trialSum φ z) := by
  have hc (i : ι) := (φ i).property.1.continuous
  unfold trialSum
  refine Grade.bounded (by fun_prop) (K := ∑ i, |z.2.1 i| * ‖boundedTest (φ i)‖)
    (by positivity) (fun y => (norm_sum_le _ _).trans ?_)
  refine Finset.sum_le_sum (fun i _ => ?_)
  rw [norm_mul,Real.norm_eq_abs (z.2.1 i)]
  exact mul_le_mul_of_nonneg_left ((boundedTest (φ i)).norm_coe_le_norm _) (abs_nonneg _)

theorem dy_trial (z : Inputs d ι) (y : ℝ) :
    HasDerivAt (trialSum φ z) (trialSum (dy ∘ φ) z y) y := by
  have hh (i : ι) : HasDerivAt (fun v => (φ i) (z.2.2,v)) (dy (φ i) (z.2.2,y)) y :=
    ((φ i).property.1.differentiable (by simp) (z.2.2,y)).hasFDerivAt.comp_hasDerivAt y
      ((hasDerivAt_const y z.2.2).prodMk (hasDerivAt_id' y))
  exact HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => (hh i).const_mul (z.2.1 i))

namespace Stage
variable (A : Stage P ι)

def vertical (z : Inputs d ι) (y : ℝ) :=
  (trialSum (dy ∘ φ) z y - A.L * P.Uy (z.1,y)) / (z.1:ℝ)^2

def verticalSlope (z : Inputs d ι) (y : ℝ) :=
  (trialSum (dy ∘ dy ∘ φ) z y - A.L * P.Uyy (z.1,y)) / (z.1:ℝ)^2

theorem grade_vertical (z : Inputs d ι) : Grade P z.1 1 (A.vertical φ z) ∧
    Grade P z.1 1 (A.verticalSlope φ z) := by
  have ht := Ioc_subset_Icc_self z.1.property
  obtain ⟨_,_,_,hy,hyy⟩ := Grade.fields P ht
  exact ⟨((((grade_trial (dy ∘ φ) z P).mono ht (Nat.zero_le 1)).sub
    (hy.const_mul A.L)).div_const _), ((((grade_trial (dy ∘ dy ∘ φ) z P).mono ht
      (Nat.zero_le 1)).sub (hyy.const_mul A.L)).div_const _)⟩

theorem vertical_deriv (z : Inputs d ι) (y : ℝ) (hy : y ∈ d.I) :
    HasDerivAt (A.vertical φ z) (A.verticalSlope φ z y) y :=
  ((dy_trial (dy ∘ φ) z y).sub ((P.dyy _ (Ioc_subset_Icc_self z.1.property) y hy).const_mul
    A.L)).div_const _

theorem vertical_section (z : Inputs d ι) :
    SectionDerivative d.I (A.vertical φ z) (A.verticalSlope φ z) := by
  refine d.section_C1 (A.vertical_deriv φ z) ?_
  have h₁ : ContinuousOn (trialSum (dy ∘ dy ∘ φ) z) d.I :=
    fun y _ => (dy_trial _ _ y).continuousAt.continuousWithinAt
  have h₂ : ContinuousOn (fun y => P.Uyy (z.1,y)) d.I :=
    (P.continuous P.Uyy (by simp)).comp
      (continuous_const.prodMk continuous_id).continuousOn
      (fun _ hy => ⟨Ioc_subset_Icc_self z.1.property,hy⟩)
  exact (h₁.sub (continuousOn_const.mul h₂)).div_const _

variable (hφ : A.test = fun i => boundedTest (φ i))
include hφ
theorem density_deriv (z : Inputs d ι) (y : ℝ) (hy : y ∈ d.I) :
    HasDerivAt (A.density z) (A.density z y * A.vertical φ z y) y := by
  have he : (A.atTime z.1).exponent z.2.1 z.2.2 =
      fun w => (trialSum φ z w - A.L * P.U (z.1,w)) / (z.1:ℝ)^2 := by
    simp only [atTime,hφ]
    rfl
  unfold density u
  rw [div_mul_eq_mul_div,he]
  exact (((dy_trial φ z y).sub ((P.dy _ (Ioc_subset_Icc_self z.1.property)
    y hy).const_mul A.L)).div_const _).exp.div_const _

theorem density_section (z : Inputs d ι) :
    SectionDerivative d.I (A.density z) (fun y => A.density z y * A.vertical φ z y) :=
  d.section_C1 (A.density_deriv φ hφ z)
    ((show ContinuousOn (A.density z) d.I from fun y hy =>
      (A.density_deriv φ hφ z y hy).continuousAt.continuousWithinAt).mul
      (show ContinuousOn (A.vertical φ z) d.I from fun y hy =>
        (A.vertical_deriv φ z y hy).continuousAt.continuousWithinAt))

theorem entropy_vertical (hL : (P.rate + 4*P.alpha) * d.T^2 ≤ A.L) (z : Inputs d ι) :
    (∫ y, log (A.density z y) ∂A.law z) ≤ ∫ y, |A.vertical φ z y| ∂A.law z :=
  A.entropy_upper hL (A.density_section φ hφ z) (A.grade_vertical φ z).1

end Stage
end
end LSV.Calibration.V5
