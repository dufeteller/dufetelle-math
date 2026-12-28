/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Algebra.Module.TransferInstance
import Mathlib.Analysis.Normed.Algebra.Basic
import Mathlib.Analysis.Normed.Module.Completion

/-! Renorm a complete pointwise product space by its common multiplication bound. -/

open scoped NNReal

set_option autoImplicit false

namespace DufetelleMath.Analysis

noncomputable section

/-- The pointwise realization of a scalar Banach algebra before rescaling its norm. -/
structure PointwiseBanachAlgebraData (X Ω : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] where
  /-- Evaluation of the represented scalar field. -/
  eval : X →ₗ[ℝ] (Ω → ℝ)
  /-- The scalar field determines the original element. -/
  inj : Function.Injective eval
  /-- The field that equals one. -/
  one : X
  /-- Multiplication of represented fields. -/
  mul : X → X → X
  /-- The value of the unit at each point. -/
  eval_one : eval one = 1
  /-- The ordinary pointwise interpretation of multiplication. -/
  eval_mul (x y : X) : eval (mul x y) = eval x * eval y
  /-- The common bound used to rescale the norm. -/
  bound : ℝ≥0
  /-- The rescaling dominates the original norm. -/
  bound_one : 1 ≤ bound
  /-- The norm budget before rescaling. -/
  mul_bound (x y : X) : ‖mul x y‖ ≤ (bound : ℝ) * ‖x‖ * ‖y‖

variable {X Ω : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A copy with the same operations and the rescaled submultiplicative norm. -/
structure PointwiseBanachAlgebra (D : PointwiseBanachAlgebraData X Ω) where
  /-- The element in the original normed space. -/
  val : X

namespace PointwiseBanachAlgebra

variable {D : PointwiseBanachAlgebraData X Ω}

private def equiv : PointwiseBanachAlgebra D ≃ X := ⟨val,mk,fun _ => rfl,fun _ => rfl⟩

instance : AddCommGroup (PointwiseBanachAlgebra D) := equiv.addCommGroup

private def addEquiv : PointwiseBanachAlgebra D ≃+ X := ⟨equiv,fun _ _ => rfl⟩

instance : Module ℝ (PointwiseBanachAlgebra D) := addEquiv.module ℝ

instance : Norm (PointwiseBanachAlgebra D) := ⟨fun x => (D.bound : ℝ)*‖x.val‖⟩

/-- The new norm is exactly the original norm times the common product bound. -/
theorem norm_def (x : PointwiseBanachAlgebra D) : ‖x‖ = (D.bound : ℝ)*‖x.val‖ := rfl

private theorem hBound (D : PointwiseBanachAlgebraData X Ω) : 1 ≤ (D.bound : ℝ) := by exact_mod_cast D.bound_one

private theorem core : NormedSpace.Core ℝ (PointwiseBanachAlgebra D) where
  norm_eq_zero_iff x := by
    change (D.bound : ℝ)*‖x.val‖ = 0 ↔ x = 0
    rw [mul_eq_zero,or_iff_right (ne_of_gt (zero_lt_one.trans_le (hBound D))),norm_eq_zero]
    exact ⟨fun h => equiv.injective h,fun h => congrArg val h⟩
  norm_nonneg _ := mul_nonneg D.bound.coe_nonneg (norm_nonneg _)
  norm_triangle x y := by
    change (D.bound : ℝ)*‖x.val+y.val‖ ≤ (D.bound : ℝ)*‖x.val‖+(D.bound : ℝ)*‖y.val‖
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (norm_add_le _ _) D.bound.coe_nonneg
  norm_smul c x := by
    change (D.bound : ℝ)*‖c • x.val‖ = ‖c‖*((D.bound : ℝ)*‖x.val‖)
    rw [norm_smul,mul_left_comm]

instance : NormedAddCommGroup (PointwiseBanachAlgebra D) := NormedAddCommGroup.ofCore core
instance : NormedSpace ℝ (PointwiseBanachAlgebra D) := NormedSpace.ofCore core

/-- The original norm is bounded by the algebra norm. -/
theorem norm_val_le (x : PointwiseBanachAlgebra D) : ‖x.val‖ ≤ ‖x‖ :=
  le_mul_of_one_le_left (norm_nonneg _) (hBound D)

instance [CompleteSpace X] : CompleteSpace (PointwiseBanachAlgebra D) := by
  let e := addEquiv (D := D)
  have hf : LipschitzWith 1 (⇑e) := LipschitzWith.of_dist_le_mul fun x y => by
    rw [dist_eq_norm,dist_eq_norm,← map_sub,NNReal.coe_one,one_mul]
    exact norm_val_le (x-y)
  have hi : LipschitzWith D.bound (⇑e.symm) := LipschitzWith.of_dist_le_mul fun x y => by
    simp only [dist_eq_norm,← map_sub]
    rfl
  exact (e.toEquiv.isUniformEmbedding hf.uniformContinuous hi.uniformContinuous).isUniformInducing.completeSpace_congr
    e.surjective |>.mpr inferInstance

private def evaluate (x : PointwiseBanachAlgebra D) : Ω → ℝ := D.eval x.val

private theorem eval_injective : Function.Injective (evaluate (D := D)) := fun _ _ h => equiv.injective (D.inj h)

instance : One (PointwiseBanachAlgebra D) := ⟨⟨D.one⟩⟩
instance : Mul (PointwiseBanachAlgebra D) := ⟨fun x y => ⟨D.mul x.val y.val⟩⟩

@[simp] private theorem evaluate_one : evaluate (1 : PointwiseBanachAlgebra D) = 1 := D.eval_one
@[simp] private theorem evaluate_mul (x y : PointwiseBanachAlgebra D) : evaluate (x*y) = evaluate x*evaluate y := D.eval_mul _ _
@[simp] private theorem evaluate_add (x y : PointwiseBanachAlgebra D) : evaluate (x+y) = evaluate x+evaluate y := D.eval.map_add _ _
@[simp] private theorem evaluate_zero : evaluate (0 : PointwiseBanachAlgebra D) = 0 := D.eval.map_zero
@[simp] private theorem evaluate_smul (c : ℝ) (x : PointwiseBanachAlgebra D) :
    evaluate (c • x) = c • evaluate x := D.eval.map_smul c _

instance : CommRing (PointwiseBanachAlgebra D) where
  __ := (inferInstance : AddCommGroup (PointwiseBanachAlgebra D))
  __ := (inferInstance : One (PointwiseBanachAlgebra D))
  __ := (inferInstance : Mul (PointwiseBanachAlgebra D))
  one_mul _ := eval_injective (by simp)
  mul_one _ := eval_injective (by simp)
  mul_assoc _ _ _ := eval_injective (by simp only [evaluate_mul,mul_assoc])
  mul_comm _ _ := eval_injective (by simp only [evaluate_mul,mul_comm])
  zero_mul _ := eval_injective (by simp)
  mul_zero _ := eval_injective (by simp)
  left_distrib _ _ _ := eval_injective (by simp only [evaluate_mul,evaluate_add,mul_add])
  right_distrib _ _ _ := eval_injective (by simp only [evaluate_mul,evaluate_add,add_mul])

instance : NormedCommRing (PointwiseBanachAlgebra D) where
  __ := (inferInstance : CommRing (PointwiseBanachAlgebra D))
  __ := (inferInstance : NormedAddCommGroup (PointwiseBanachAlgebra D))
  dist_eq := dist_eq_norm_neg_add
  norm_mul_le x y := by
    change (D.bound : ℝ)*‖D.mul x.val y.val‖ ≤ ((D.bound : ℝ)*‖x.val‖)*((D.bound : ℝ)*‖y.val‖)
    exact (mul_le_mul_of_nonneg_left (D.mul_bound x.val y.val) D.bound.coe_nonneg).trans_eq (by ring)

instance : Algebra ℝ (PointwiseBanachAlgebra D) := Algebra.ofModule
  (fun _ _ _ => eval_injective (by simp only [evaluate_mul,evaluate_smul,smul_mul_assoc]))
  (fun _ _ _ => eval_injective (by simp only [evaluate_mul,evaluate_smul,mul_smul_comm]))

instance : NormedAlgebra ℝ (PointwiseBanachAlgebra D) := ⟨norm_smul_le⟩

instance [Nonempty Ω] : Nontrivial (PointwiseBanachAlgebra D) := by
  refine ⟨⟨1,0,fun h => ?_⟩⟩
  obtain ⟨a⟩ := ‹Nonempty Ω›
  have hval := congrArg (fun x : PointwiseBanachAlgebra D => evaluate x a) h
  exact one_ne_zero (by simpa only [evaluate_one,evaluate_zero,Pi.one_apply,Pi.zero_apply] using hval)

/-- Evaluation at one point preserves the ring operations and real scalars. -/
def evalAlgHom (a : Ω) : PointwiseBanachAlgebra D →ₐ[ℝ] ℝ where
  toFun := fun x => evaluate x a
  map_zero' := congrFun evaluate_zero a
  map_one' := congrFun evaluate_one a
  map_add' x y := congrFun (evaluate_add x y) a
  map_mul' x y := congrFun (evaluate_mul x y) a
  commutes' c := by
    change evaluate (algebraMap ℝ (PointwiseBanachAlgebra D) c) a = c
    rw [Algebra.algebraMap_eq_smul_one,evaluate_smul,evaluate_one]
    exact mul_one c

/-- Pointwise evaluation on the whole domain determines the algebra element. -/
theorem ext_eval {x y : PointwiseBanachAlgebra D} (h : ∀ a, evalAlgHom a x = evalAlgHom a y) : x = y :=
  eval_injective (funext h)

end PointwiseBanachAlgebra

end
end DufetelleMath.Analysis
