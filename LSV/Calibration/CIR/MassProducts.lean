/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.MassSpatial

/-!
# Local integrability of each homogeneous coefficient and its derivative against any flux
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5.Parabolic (Field)
open CIR.Dynamic (Budget)
open Sequence.Limit (WeakSolution)
open LSV.Interval (Cylinder Model)
namespace Quadratic.Construction
variable {D : Market} {P : Parameters} {μ : ProbabilityMeasure (ℝ × ℝ)} {m : ℕ}
  (U : Construction D P μ m) {z : ℝ × ℝ} {K p : ℝ}

open LSV.Interval (SectionDerivative)
open Sequence.Limit (expense)

open Flux (radius radius_pos radius_le radius_limit)
open Chain (area line spanTime row smear rate Pulse)
variable {c d L : ℝ} {ι : Type} [Fintype ι] (s : ι → ℕ) {o : ι}

open Truncated (Expr Test)
open scoped ContDiff
variable (u : Expr ι) (j : ι)


theorem expression_mul {g : Field} (hi : Integrable g U.law) :
    Integrable (fun z => (U.expression s u).value z*g z) U.law := by
  obtain ⟨A,hA⟩ := Chain.Many.bounds (u.smooth (b := fun i => cap P (s i))
    (a := fun _ => 1/3) (fun _ => by norm_num))
  apply hi.bdd_mul (U.expression s u).measurable.aestronglyMeasurable (c := A)
  filter_upwards [U.paid_values] with z hz
  rw [Real.norm_eq_abs,← U.expression_value s u hz]
  exact hA.bound _ ⟨fun i => (U.ratio_bounds (s i) hz).1,fun i => (U.ratio_bounds (s i) hz).2⟩

theorem expression_dx (hw : Integrable U.burden U.law) :
    Integrable (fun z => (U.expression s u).dx z*U.flow (s j) z) U.law := by
  induction u with
  | const _ =>
    simp [expression,Expr.test,Truncated.Test.constant]
  | ratio i k c =>
    have he (z) : (U.expression s (.ratio i k c)).dx z = U.dLog (s i) z-U.dLog (s k) z := by
      simp only [expression,Expr.test,Truncated.Test.sub,Function.comp_apply,logTest,
        Truncated.Test.constant,dLog,sub_zero,sub_sub_sub_cancel_right]
    simp only [he,sub_mul]
    exact (U.product_integrable _ _ hw).sub (U.product_integrable _ _ hw)
  | minus u w h g =>
    simp only [expression,Expr.test,Truncated.Test.sub,sub_mul]
    exact h.sub g
  | plus u w h g =>
    simp only [expression,Expr.test,Truncated.Test.plus,add_mul]
    exact h.add g
  | times u w h g =>
    have hh := (U.expression_mul s w h).fun_add (U.expression_mul s u g)
    refine hh.congr (ae_of_all _ fun z => ?_)
    simp only [expression,Expr.test,Truncated.Test.mul]
    ring
  | apply f hf u h =>
    have hh := U.expression_mul s (.apply (deriv f) hf.deriv' u) h
    refine hh.congr (ae_of_all _ fun z => ?_)
    simp only [expression,Expr.test,Truncated.Test.apply,mul_assoc]

theorem expression_costs (H : Interior D c d) (hw : Integrable U.burden U.law) :
    Integrable (fun z => (U.expression s u).value z*U.densityMass (s j) z) (area c d) ∧
    Integrable (fun z => (U.expression s u).value z*U.densityFlow (s j) z) (area c d) ∧
    Integrable (fun z => (U.expression s u).value z*U.densitySource (s j) z) (area c d) ∧
    Integrable (fun z => (U.expression s u).dx z*U.densityFlow (s j) z) (area c d) :=
  ⟨U.weighted_product H (U.expression s u).measurable (U.layer_meas _)
      (U.expression_mul s u (U.layer_paid _)),
    U.weighted_product H (U.expression s u).measurable (U.flow_meas _)
      (U.expression_mul s u (U.flow_int _ hw)),
    U.weighted_product H (U.expression s u).measurable (U.reaction_meas _)
      (U.expression_mul s u (U.reaction_int _ hw)),
    U.weighted_product H (U.expression s u).slope (U.flow_meas _)
      (U.expression_dx s u j hw)⟩
end Quadratic.Construction
end
end LSV.Calibration.CIR
