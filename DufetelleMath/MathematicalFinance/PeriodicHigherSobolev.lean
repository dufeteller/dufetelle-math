/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.PeriodicSmoothSobolev
import Foundations.Analysis.TimePrimitiveLp
import LSV.PeriodicMixedLeibniz

/-! Periodic Sobolev graphs of arbitrary integer order, realized by the
closures of tuples of square-integrable derivatives. -/

open LSV LSV.CommonMarginal MeasureTheory Set
open scoped ContDiff

namespace DufetelleMath.MathematicalFinance

noncomputable section

/-- The spatial multiindices of total order at most `s`. -/
abbrev PeriodicDerivativeIndex (s : ℕ) :=
  {α : Fin (s + 1) × Fin (s + 1) // (α.1 : ℕ) + (α.2 : ℕ) ≤ s}

private def periodicTestDx (Lx Ly : ℝ) : Module.End ℝ (smoothPeriodicFunctions Lx Ly) where
  toFun u := ⟨partialX u.val, smooth_partialX _ u.prop.1,
    periodicXY_partialX _ Lx Ly u.prop.1 u.prop.2⟩
  map_add' u v := Subtype.ext (partialX_test_add _ _ u.prop.1 v.prop.1)
  map_smul' _r u := Subtype.ext (partialX_test_const_mul _ _ u.prop.1)

private def periodicTestDy (Lx Ly : ℝ) : Module.End ℝ (smoothPeriodicFunctions Lx Ly) where
  toFun u := ⟨partialY u.val, smooth_partialY _ u.prop.1,
    periodicXY_partialY _ Lx Ly u.prop.1 u.prop.2⟩
  map_add' u v := Subtype.ext (partialY_test_add _ _ u.prop.1 v.prop.1)
  map_smul' _r u := Subtype.ext (partialY_test_const_mul _ _ u.prop.1)

private theorem periodicTestDx_pow_val {Lx Ly : ℝ} (n : ℕ) (u : smoothPeriodicFunctions Lx Ly) :
    ((periodicTestDx Lx Ly ^ n) u).val = repeatedPartialX n u.val := by
  induction n with
  | zero => simp [repeatedPartialX]
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply]
    exact congrArg partialX ih

private theorem periodicTestDy_pow_val {Lx Ly : ℝ} (n : ℕ) (u : smoothPeriodicFunctions Lx Ly) :
    ((periodicTestDy Lx Ly ^ n) u).val = repeatedPartialY n u.val := by
  induction n with
  | zero => simp [repeatedPartialY]
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply]
    exact congrArg partialY ih

private def periodicTestValue (Lx Ly : ℝ) : smoothPeriodicFunctions Lx Ly →ₗ[ℝ] PeriodicRectangleL2 Lx Ly where
  toFun u := (continuous_memLp_periodicRectangle Lx Ly u.prop.1.continuous).toLp u.val
  map_add' u v := MemLp.toLp_add (continuous_memLp_periodicRectangle Lx Ly u.prop.1.continuous)
    (continuous_memLp_periodicRectangle Lx Ly v.prop.1.continuous)
  map_smul' r u := MemLp.toLp_const_smul r (continuous_memLp_periodicRectangle Lx Ly u.prop.1.continuous)

private def periodicTestDerivative {Lx Ly : ℝ} {s : ℕ} (α : PeriodicDerivativeIndex s) :
    Module.End ℝ (smoothPeriodicFunctions Lx Ly) :=
  (periodicTestDx Lx Ly ^ (α.val.1 : ℕ)) * (periodicTestDy Lx Ly ^ (α.val.2 : ℕ))

/-- The finite tuple of derivative classes of a smooth periodic field. -/
def smoothPeriodicHigherSobolevJet (Lx Ly : ℝ) (s : ℕ) :
    smoothPeriodicFunctions Lx Ly →ₗ[ℝ] (PeriodicDerivativeIndex s → PeriodicRectangleL2 Lx Ly) :=
  LinearMap.pi fun α => (periodicTestValue Lx Ly).comp (periodicTestDerivative α)

/-- Each component of the smooth jet represents the classical mixed
partial derivative on the physical periodic cell. -/
theorem smoothPeriodicHigherSobolevJet_coe (Lx Ly : ℝ) (s : ℕ)
    (u : smoothPeriodicFunctions Lx Ly) (α : PeriodicDerivativeIndex s) :
    smoothPeriodicHigherSobolevJet Lx Ly s u α =ᵐ[(cellMeasure Lx).prod (cellMeasure Ly)]
      mixedPartial ((α.val.1 : ℕ), (α.val.2 : ℕ)) u.val := by
  let w := periodicTestDerivative α u
  have hw : w.val = mixedPartial ((α.val.1 : ℕ), (α.val.2 : ℕ)) u.val := by
    change ((periodicTestDx Lx Ly ^ (α.val.1 : ℕ) * periodicTestDy Lx Ly ^ (α.val.2 : ℕ)) u).val = _
    rw [Module.End.mul_apply, periodicTestDx_pow_val, periodicTestDy_pow_val]
    rfl
  exact ((continuous_memLp_periodicRectangle Lx Ly w.prop.1.continuous).coeFn_toLp).trans
    (Filter.EventuallyEq.of_eq hw)

/-- The periodic integer-order Sobolev space as the closure of the
smooth jets in the finite product of L² spaces. -/
def periodicSobolevHn (Lx Ly : ℝ) (s : ℕ) :
    Submodule ℝ (PeriodicDerivativeIndex s → PeriodicRectangleL2 Lx Ly) :=
  (smoothPeriodicHigherSobolevJet Lx Ly s).range.topologicalClosure

/-- The higher Sobolev graph is complete with its finite product norm. -/
theorem completeSpace_periodicSobolevHn (Lx Ly : ℝ) (s : ℕ) :
    CompleteSpace (periodicSobolevHn Lx Ly s) :=
  (Submodule.isClosed_topologicalClosure (smoothPeriodicHigherSobolevJet Lx Ly s).range).completeSpace_coe

/-- Smooth periodic fields, represented by all derivatives in the graph,
are dense for its finite product norm. -/
def smoothPeriodicHigherSobolevLinearMap (Lx Ly : ℝ) (s : ℕ) :
    smoothPeriodicFunctions Lx Ly →ₗ[ℝ] periodicSobolevHn Lx Ly s :=
  (smoothPeriodicHigherSobolevJet Lx Ly s).codRestrict (periodicSobolevHn Lx Ly s)
    (fun u => subset_closure (LinearMap.mem_range_self _ u))

theorem denseRange_smoothPeriodicHigherSobolevLinearMap (Lx Ly : ℝ) (s : ℕ) :
    DenseRange (smoothPeriodicHigherSobolevLinearMap Lx Ly s) := by
  let H := periodicSobolevHn Lx Ly s
  let j := smoothPeriodicHigherSobolevLinearMap Lx Ly s
  have image : Subtype.val '' range j = range (smoothPeriodicHigherSobolevJet Lx Ly s) := by
    rw [← range_comp]
    rfl
  intro v
  change v ∈ closure (range j)
  rw [Topology.IsEmbedding.subtypeVal.closure_eq_preimage_closure_image, image]
  exact v.prop

private def PeriodicDerivativeIndex.lift {r s : ℕ} (h : r ≤ s)
    (α : PeriodicDerivativeIndex r) : PeriodicDerivativeIndex s :=
  ⟨(Fin.castLE (Nat.succ_le_succ h) α.val.1, Fin.castLE (Nat.succ_le_succ h) α.val.2), α.prop.trans h⟩

private def periodicDerivativeRestriction (Lx Ly : ℝ) {r s : ℕ} (h : r ≤ s) :
    (PeriodicDerivativeIndex s → PeriodicRectangleL2 Lx Ly) →L[ℝ]
      (PeriodicDerivativeIndex r → PeriodicRectangleL2 Lx Ly) :=
  ContinuousLinearMap.pi fun α => ContinuousLinearMap.proj (PeriodicDerivativeIndex.lift h α)

/-- Dropping the higher-order coordinates maps the periodic Sobolev graph
continuously to every lower integer order. -/
def periodicSobolevHnRestrict (Lx Ly : ℝ) {r s : ℕ} (h : r ≤ s) :
    periodicSobolevHn Lx Ly s →L[ℝ] periodicSobolevHn Lx Ly r := by
  let P := periodicDerivativeRestriction Lx Ly h
  let V := periodicSobolevHn Lx Ly r
  let W := periodicSobolevHn Lx Ly s
  refine (P.comp W.subtypeL).codRestrict V fun u => ?_
  have closed : IsClosed (P ⁻¹' (V : Set (PeriodicDerivativeIndex r → PeriodicRectangleL2 Lx Ly))) :=
    (Submodule.isClosed_topologicalClosure _).preimage P.continuous
  have sub : range (smoothPeriodicHigherSobolevJet Lx Ly s) ⊆ P ⁻¹' (V : Set _) := by
    rintro _ ⟨f, rfl⟩
    change P (smoothPeriodicHigherSobolevJet Lx Ly s f) ∈ V
    have eq : P (smoothPeriodicHigherSobolevJet Lx Ly s f) = smoothPeriodicHigherSobolevJet Lx Ly r f := rfl
    rw [eq]
    exact subset_closure (LinearMap.mem_range_self _ f)
  exact closure_minimal sub closed u.prop

/-- Restricting the derivative tuple does not increase its graph norm. -/
theorem norm_periodicSobolevHnRestrict_apply_le (Lx Ly : ℝ) {r s : ℕ} (h : r ≤ s)
    (u : periodicSobolevHn Lx Ly s) : ‖periodicSobolevHnRestrict Lx Ly h u‖ ≤ ‖u‖ := by
  change ‖periodicDerivativeRestriction Lx Ly h u.val‖ ≤ ‖u.val‖
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun α => norm_le_pi_norm _ (PeriodicDerivativeIndex.lift h α)

private def PeriodicDerivativeIndex.ofTotalLe {s : ℕ} (i j : ℕ) (h : i + j ≤ s) :
    PeriodicDerivativeIndex s :=
  ⟨(⟨i, Nat.lt_succ_of_le ((Nat.le_add_right i j).trans h)⟩,
    ⟨j, Nat.lt_succ_of_le ((Nat.le_add_left j i).trans h)⟩), h⟩

private def periodicFirstJet (Lx Ly : ℝ) {s : ℕ} (h : 1 ≤ s) :
    (PeriodicDerivativeIndex s → PeriodicRectangleL2 Lx Ly) →L[ℝ]
      PeriodicRectangleL2 Lx Ly × PeriodicRectangleL2 Lx Ly × PeriodicRectangleL2 Lx Ly :=
  let value := ContinuousLinearMap.proj (PeriodicDerivativeIndex.ofTotalLe 0 0 (Nat.zero_le s))
  let dx := ContinuousLinearMap.proj (PeriodicDerivativeIndex.ofTotalLe 1 0 (by simpa using h))
  let dy := ContinuousLinearMap.proj (PeriodicDerivativeIndex.ofTotalLe 0 1 (by simpa using h))
  value.prod (dx.prod dy)

/-- The order-one coordinates of a higher Sobolev field lie in the
original periodic energy Sobolev space. -/
def periodicSobolevHnToH1 (Lx Ly : ℝ) {s : ℕ} (h : 1 ≤ s) :
    periodicSobolevHn Lx Ly s →L[ℝ] periodicSobolevH1 Lx Ly := by
  let P := periodicFirstJet Lx Ly h
  let W := periodicSobolevHn Lx Ly s
  let V := periodicSobolevH1 Lx Ly
  refine (P.comp W.subtypeL).codRestrict V fun u => ?_
  have closed : IsClosed (P ⁻¹' (V : Set (PeriodicRectangleL2 Lx Ly × PeriodicRectangleL2 Lx Ly ×
      PeriodicRectangleL2 Lx Ly))) := (Submodule.isClosed_topologicalClosure _).preimage P.continuous
  have sub : range (smoothPeriodicHigherSobolevJet Lx Ly s) ⊆ P ⁻¹' (V : Set _) := by
    rintro _ ⟨f, rfl⟩
    change P (smoothPeriodicHigherSobolevJet Lx Ly s f) ∈ V
    have eq : P (smoothPeriodicHigherSobolevJet Lx Ly s f) = (smoothPeriodicSobolevLinearJet Lx Ly f).val := rfl
    rw [eq]
    exact (smoothPeriodicSobolevLinearJet Lx Ly f).prop
  exact closure_minimal sub closed u.prop

/-- The order-one coordinates have norm bounded by the higher graph norm. -/
theorem norm_periodicSobolevHnToH1_apply_le (Lx Ly : ℝ) {s : ℕ} (h : 1 ≤ s)
    (u : periodicSobolevHn Lx Ly s) : ‖periodicSobolevHnToH1 Lx Ly h u‖ ≤ ‖u‖ := by
  change max ‖u.val (PeriodicDerivativeIndex.ofTotalLe 0 0 (Nat.zero_le s))‖
    (max ‖u.val (PeriodicDerivativeIndex.ofTotalLe 1 0 (by simpa using h))‖
      ‖u.val (PeriodicDerivativeIndex.ofTotalLe 0 1 (by simpa using h))‖) ≤ ‖u.val‖
  exact max_le (norm_le_pi_norm _ _) (max_le (norm_le_pi_norm _ _) (norm_le_pi_norm _ _))

private theorem periodicTestDx_commute_Dy (Lx Ly : ℝ) :
    Commute (periodicTestDx Lx Ly) (periodicTestDy Lx Ly) := by
  apply LinearMap.ext
  intro u
  exact Subtype.ext (smooth_partialX_partialY_commute u.val u.prop.1)

/-- Increase the price derivative index by one. -/
def PeriodicDerivativeIndex.shiftX {s : ℕ} (α : PeriodicDerivativeIndex s) :
    PeriodicDerivativeIndex (s + 1) :=
  ofTotalLe (α.val.1.val + 1) α.val.2.val
    (by
      have h := α.prop
      omega)

/-- Increase the factor derivative index by one. -/
def PeriodicDerivativeIndex.shiftY {s : ℕ} (α : PeriodicDerivativeIndex s) :
    PeriodicDerivativeIndex (s + 1) :=
  ofTotalLe α.val.1.val (α.val.2.val + 1) (by
    have h := α.prop
    omega)

private def periodicCoordinateSelection (Lx Ly : ℝ) {s : ℕ}
    (idx : PeriodicDerivativeIndex s → PeriodicDerivativeIndex (s + 1)) :
    (PeriodicDerivativeIndex (s + 1) → PeriodicRectangleL2 Lx Ly) →L[ℝ]
      (PeriodicDerivativeIndex s → PeriodicRectangleL2 Lx Ly) :=
  ContinuousLinearMap.pi fun α => ContinuousLinearMap.proj (idx α)

private def periodicHigherDerivativeFromIndices (Lx Ly : ℝ) (s : ℕ)
    (D : Module.End ℝ (smoothPeriodicFunctions Lx Ly))
    (idx : PeriodicDerivativeIndex s → PeriodicDerivativeIndex (s + 1))
    (hD : ∀ α, periodicTestDerivative (Lx := Lx) (Ly := Ly) α * D = periodicTestDerivative (idx α)) :
    periodicSobolevHn Lx Ly (s + 1) →L[ℝ] periodicSobolevHn Lx Ly s := by
  let P := periodicCoordinateSelection Lx Ly idx
  let V := periodicSobolevHn Lx Ly s
  let W := periodicSobolevHn Lx Ly (s + 1)
  refine (P.comp W.subtypeL).codRestrict V fun u => ?_
  have closed : IsClosed (P ⁻¹' (V : Set (PeriodicDerivativeIndex s → PeriodicRectangleL2 Lx Ly))) :=
    (Submodule.isClosed_topologicalClosure _).preimage P.continuous
  have sub : range (smoothPeriodicHigherSobolevJet Lx Ly (s + 1)) ⊆ P ⁻¹' (V : Set _) := by
    rintro _ ⟨f, rfl⟩
    change P (smoothPeriodicHigherSobolevJet Lx Ly (s + 1) f) ∈ V
    have eq : P (smoothPeriodicHigherSobolevJet Lx Ly (s + 1) f) = smoothPeriodicHigherSobolevJet Lx Ly s (D f) := by
      funext α
      change periodicTestValue Lx Ly (periodicTestDerivative (idx α) f) =
        periodicTestValue Lx Ly (periodicTestDerivative α (D f))
      rw [← Module.End.mul_apply, hD]
    rw [eq]
    exact subset_closure (LinearMap.mem_range_self _ (D f))
  exact closure_minimal sub closed u.prop

private theorem periodicTestDerivative_shiftX (Lx Ly : ℝ) {s : ℕ} (α : PeriodicDerivativeIndex s) :
    periodicTestDerivative (Lx := Lx) (Ly := Ly) α * periodicTestDx Lx Ly =
      periodicTestDerivative (α.shiftX) := by
  change (periodicTestDx Lx Ly ^ α.val.1.val * periodicTestDy Lx Ly ^ α.val.2.val) * periodicTestDx Lx Ly =
    periodicTestDx Lx Ly ^ (α.val.1.val + 1) * periodicTestDy Lx Ly ^ α.val.2.val
  rw [mul_assoc, ((periodicTestDx_commute_Dy Lx Ly).symm.pow_left _).eq, ← mul_assoc, ← pow_succ]

private theorem periodicTestDerivative_shiftY (Lx Ly : ℝ) {s : ℕ} (α : PeriodicDerivativeIndex s) :
    periodicTestDerivative (Lx := Lx) (Ly := Ly) α * periodicTestDy Lx Ly =
      periodicTestDerivative (α.shiftY) := by
  change (periodicTestDx Lx Ly ^ α.val.1.val * periodicTestDy Lx Ly ^ α.val.2.val) * periodicTestDy Lx Ly =
    periodicTestDx Lx Ly ^ α.val.1.val * periodicTestDy Lx Ly ^ (α.val.2.val + 1)
  rw [mul_assoc, ← pow_succ]

/-- The price derivative acts continuously from order `s+1` into order `s`. -/
def periodicSobolevHnDx (Lx Ly : ℝ) (s : ℕ) :
    periodicSobolevHn Lx Ly (s + 1) →L[ℝ] periodicSobolevHn Lx Ly s :=
  periodicHigherDerivativeFromIndices Lx Ly s (periodicTestDx Lx Ly) PeriodicDerivativeIndex.shiftX
    (periodicTestDerivative_shiftX Lx Ly)

/-- The factor derivative acts continuously from order `s+1` into order `s`. -/
def periodicSobolevHnDy (Lx Ly : ℝ) (s : ℕ) :
    periodicSobolevHn Lx Ly (s + 1) →L[ℝ] periodicSobolevHn Lx Ly s :=
  periodicHigherDerivativeFromIndices Lx Ly s (periodicTestDy Lx Ly) PeriodicDerivativeIndex.shiftY
    (periodicTestDerivative_shiftY Lx Ly)

/-- Restricting the jet of a smooth field keeps its derivatives through the
lower order. -/
theorem periodicSobolevHnRestrict_on_smooth (Lx Ly : ℝ) {r s : ℕ} (h : r ≤ s)
    (u : smoothPeriodicFunctions Lx Ly) :
    periodicSobolevHnRestrict Lx Ly h (smoothPeriodicHigherSobolevLinearMap Lx Ly s u) =
      smoothPeriodicHigherSobolevLinearMap Lx Ly r u := rfl

/-- The bounded price derivative is the classical derivative on smooth
periodic fields. -/
theorem periodicSobolevHnDx_on_smooth (Lx Ly : ℝ) (s : ℕ) (u : smoothPeriodicFunctions Lx Ly) :
    periodicSobolevHnDx Lx Ly s (smoothPeriodicHigherSobolevLinearMap Lx Ly (s + 1) u) =
      smoothPeriodicHigherSobolevLinearMap Lx Ly s
        ⟨partialX u.val, smooth_partialX _ u.prop.1, periodicXY_partialX _ Lx Ly u.prop.1 u.prop.2⟩ := by
  apply Subtype.ext
  funext α
  change periodicTestValue Lx Ly (periodicTestDerivative α.shiftX u) =
    periodicTestValue Lx Ly (periodicTestDerivative α (periodicTestDx Lx Ly u))
  rw [← Module.End.mul_apply, periodicTestDerivative_shiftX]

/-- The bounded factor derivative is the classical derivative on smooth
periodic fields. -/
theorem periodicSobolevHnDy_on_smooth (Lx Ly : ℝ) (s : ℕ) (u : smoothPeriodicFunctions Lx Ly) :
    periodicSobolevHnDy Lx Ly s (smoothPeriodicHigherSobolevLinearMap Lx Ly (s + 1) u) =
      smoothPeriodicHigherSobolevLinearMap Lx Ly s
        ⟨partialY u.val, smooth_partialY _ u.prop.1, periodicXY_partialY _ Lx Ly u.prop.1 u.prop.2⟩ := by
  apply Subtype.ext
  funext α
  change periodicTestValue Lx Ly (periodicTestDerivative α.shiftY u) =
    periodicTestValue Lx Ly (periodicTestDerivative α (periodicTestDy Lx Ly u))
  rw [← Module.End.mul_apply, periodicTestDerivative_shiftY]

@[simp]
theorem periodicSobolevHnDx_val (Lx Ly : ℝ) (s : ℕ)
    (u : periodicSobolevHn Lx Ly (s + 1)) (α : PeriodicDerivativeIndex s) :
    (periodicSobolevHnDx Lx Ly s u).val α = u.val α.shiftX := rfl

@[simp]
theorem periodicSobolevHnDy_val (Lx Ly : ℝ) (s : ℕ)
    (u : periodicSobolevHn Lx Ly (s + 1)) (α : PeriodicDerivativeIndex s) :
    (periodicSobolevHnDy Lx Ly s u).val α = u.val α.shiftY := rfl

/-- The price derivative is contractive for the chosen graph norms. -/
theorem norm_periodicSobolevHnDx_apply_le (Lx Ly : ℝ) (s : ℕ)
    (u : periodicSobolevHn Lx Ly (s + 1)) : ‖periodicSobolevHnDx Lx Ly s u‖ ≤ ‖u‖ := by
  change ‖periodicCoordinateSelection Lx Ly PeriodicDerivativeIndex.shiftX u.val‖ ≤ ‖u.val‖
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun α =>
    norm_le_pi_norm _ (PeriodicDerivativeIndex.shiftX α)

/-- The factor derivative is contractive for the chosen graph norms. -/
theorem norm_periodicSobolevHnDy_apply_le (Lx Ly : ℝ) (s : ℕ)
    (u : periodicSobolevHn Lx Ly (s + 1)) : ‖periodicSobolevHnDy Lx Ly s u‖ ≤ ‖u‖ := by
  change ‖periodicCoordinateSelection Lx Ly PeriodicDerivativeIndex.shiftY u.val‖ ≤ ‖u.val‖
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun α =>
    norm_le_pi_norm _ (PeriodicDerivativeIndex.shiftY α)

/-- The order-`s+1` Sobolev norm is recovered from the order-`s`
restriction and both first spatial derivatives. -/
theorem norm_periodicSobolevHn_succ_eq (Lx Ly : ℝ) (s : ℕ)
    (u : periodicSobolevHn Lx Ly (s + 1)) :
    ‖u‖ = max ‖periodicSobolevHnRestrict Lx Ly (Nat.le_succ s) u‖
      (max ‖periodicSobolevHnDx Lx Ly s u‖ ‖periodicSobolevHnDy Lx Ly s u‖) := by
  let R := periodicSobolevHnRestrict Lx Ly (Nat.le_succ s)
  let Dx := periodicSobolevHnDx Lx Ly s
  let Dy := periodicSobolevHnDy Lx Ly s
  have upper := max_le (norm_periodicSobolevHnRestrict_apply_le Lx Ly (Nat.le_succ s) u)
    (max_le (norm_periodicSobolevHnDx_apply_le Lx Ly s u) (norm_periodicSobolevHnDy_apply_le Lx Ly s u))
  refine le_antisymm ?_ upper
  change ‖u.val‖ ≤ max ‖R u‖ (max ‖Dx u‖ ‖Dy u‖)
  apply (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans (le_max_left _ _))).mpr
  intro α
  rcases α with ⟨⟨⟨i, hi⟩, ⟨j, hj⟩⟩, hij⟩
  change i + j ≤ s + 1 at hij
  by_cases h : i + j ≤ s
  · let β := PeriodicDerivativeIndex.ofTotalLe i j h
    change ‖(R u).val β‖ ≤ _
    exact (norm_le_pi_norm _ β).trans (le_max_left _ _)
  · cases i with
    | zero =>
      cases j with
      | zero => omega
      | succ j =>
        let β := PeriodicDerivativeIndex.ofTotalLe 0 j (by omega : 0 + j ≤ s)
        change ‖(Dy u).val β‖ ≤ _
        exact (norm_le_pi_norm _ β).trans ((le_max_right _ _).trans (le_max_right _ _))
    | succ i =>
      let β := PeriodicDerivativeIndex.ofTotalLe i j (by omega : i + j ≤ s)
      change ‖(Dx u).val β‖ ≤ _
      exact (norm_le_pi_norm _ β).trans ((le_max_left _ _).trans (le_max_right _ _))

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 1700000 in
/-- The corresponding Bochner norm is bounded by the sum of the three
lower-order Bochner norms. -/
theorem norm_periodicSobolevHn_succ_lp_le {μ : Measure ℝ} (Lx Ly : ℝ) (s : ℕ)
    (u : Lp (periodicSobolevHn Lx Ly (s + 1)) 2 μ) :
    @norm (Lp (periodicSobolevHn Lx Ly (s + 1)) 2 μ) Lp.instNorm u ≤
      ‖(periodicSobolevHnRestrict Lx Ly (Nat.le_succ s)).compLpL 2 μ u‖ +
      ‖(periodicSobolevHnDx Lx Ly s).compLpL 2 μ u‖ +
      ‖(periodicSobolevHnDy Lx Ly s).compLpL 2 μ u‖ := by
  let R := periodicSobolevHnRestrict Lx Ly (Nat.le_succ s)
  let Dx := periodicSobolevHnDx Lx Ly s
  let Dy := periodicSobolevHnDy Lx Ly s
  let V := periodicSobolevHn Lx Ly s
  let r := R.compLpL 2 μ u
  let x := Dx.compLpL 2 μ u
  let y := Dy.compLpL 2 μ u
  let scalar (v : Lp V 2 μ) := (Lp.memLp v).norm.toLp (fun t => ‖v t‖)
  have scalarNorm (v : Lp V 2 μ) : ‖scalar v‖ = ‖v‖ := by
    exact (Lp.norm_toLp _ _).trans (congrArg ENNReal.toReal (eLpNorm_norm _ (Lp.aestronglyMeasurable v)))
  have en (v : Lp V 2 μ) : scalar v =ᵐ[μ] fun t => ‖v t‖ := (Lp.memLp v).norm.coeFn_toLp
  let sum := scalar r + scalar x + scalar y
  have point : ∀ᵐ t ∂μ, ‖u t‖ ≤ ‖sum t‖ := by
    filter_upwards [R.coeFn_compLpL u, Dx.coeFn_compLpL u, Dy.coeFn_compLpL u,
      en r, en x, en y, Lp.coeFn_add (scalar r) (scalar x),
      Lp.coeFn_add (scalar r + scalar x) (scalar y)] with t hr hx hy er ex ey ea eb
    change r t = R (u t) at hr
    change x t = Dx (u t) at hx
    change y t = Dy (u t) at hy
    change ‖u t‖ ≤ ‖(scalar r + scalar x + scalar y) t‖
    rw [eb, Pi.add_apply, ea, Pi.add_apply, er, ex, ey, Real.norm_of_nonneg (by positivity), hr, hx, hy,
      norm_periodicSobolevHn_succ_eq Lx Ly s (u t)]
    have hR := norm_nonneg (R (u t))
    have hX := norm_nonneg (Dx (u t))
    have hY := norm_nonneg (Dy (u t))
    exact max_le (by linarith) (max_le (by linarith) (by linarith))
  change ‖u‖ ≤ ‖r‖ + ‖x‖ + ‖y‖
  calc
    ‖u‖ ≤ ‖sum‖ := Lp.norm_le_norm_of_ae_le point
    _ ≤ ‖scalar r + scalar x‖ + ‖scalar y‖ := norm_add_le _ _
    _ ≤ ‖scalar r‖ + ‖scalar x‖ + ‖scalar y‖ := add_le_add (norm_add_le _ _) le_rfl
    _ = ‖r‖ + ‖x‖ + ‖y‖ := by rw [scalarNorm, scalarNorm, scalarNorm]

/-- Restricting the derivative jet before or after price differentiation
selects the same coordinates. -/
theorem periodicSobolevHnDx_comp_restrict (Lx Ly : ℝ) {r s : ℕ} (h : r ≤ s) :
    (periodicSobolevHnDx Lx Ly r).comp (periodicSobolevHnRestrict Lx Ly (Nat.succ_le_succ h)) =
      (periodicSobolevHnRestrict Lx Ly h).comp (periodicSobolevHnDx Lx Ly s) := by
  apply ContinuousLinearMap.ext
  intro u
  apply Subtype.ext
  funext α
  rfl

/-- Restricting the derivative jet before or after factor differentiation
selects the same coordinates. -/
theorem periodicSobolevHnDy_comp_restrict (Lx Ly : ℝ) {r s : ℕ} (h : r ≤ s) :
    (periodicSobolevHnDy Lx Ly r).comp (periodicSobolevHnRestrict Lx Ly (Nat.succ_le_succ h)) =
      (periodicSobolevHnRestrict Lx Ly h).comp (periodicSobolevHnDy Lx Ly s) := by
  apply ContinuousLinearMap.ext
  intro u
  apply Subtype.ext
  funext α
  rfl

/-- Price and factor differentiation commute on the closed higher graphs. -/
theorem periodicSobolevHnDx_comp_dy (Lx Ly : ℝ) (s : ℕ) :
    (periodicSobolevHnDx Lx Ly s).comp (periodicSobolevHnDy Lx Ly (s + 1)) =
      (periodicSobolevHnDy Lx Ly s).comp (periodicSobolevHnDx Lx Ly (s + 1)) := by
  apply ContinuousLinearMap.ext
  intro u
  apply Subtype.ext
  funext α
  rfl

section HigherEnergy

set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 850000

/-- The order-`s` parabolic graph has its value in `H^(s+2)` and its
weak time derivative in `H^s`, with zero initial trace in `H^s`. -/
def periodicHigherEnergyGraph (Lx Ly T : ℝ) (s : ℕ) :=
  Analysis.zeroTraceTimeGraph (H := periodicSobolevHn Lx Ly (s + 2))
    (E := periodicSobolevHn Lx Ly s) (μ := volume.restrict (Ioc 0 T))
    (periodicSobolevHnRestrict Lx Ly (Nat.le_add_right s 2)) 0

/-- The higher parabolic graph is complete with the inherited norm. -/
theorem completeSpace_periodicHigherEnergyGraph (Lx Ly T : ℝ) (s : ℕ) :
    CompleteSpace (periodicHigherEnergyGraph Lx Ly T s) := by
  let _ : CompleteSpace (periodicSobolevHn Lx Ly (s + 2)) := completeSpace_periodicSobolevHn Lx Ly (s + 2)
  let _ : CompleteSpace (periodicSobolevHn Lx Ly s) := completeSpace_periodicSobolevHn Lx Ly s
  exact Analysis.completeSpace_zeroTraceTimeGraph (μ := volume.restrict (Ioc 0 T))
    (periodicSobolevHnRestrict Lx Ly (Nat.le_add_right s 2)) 0

private theorem periodicSobolevHnRestrict_comp {Lx Ly : ℝ} {r s t : ℕ} (hrs : r ≤ s) (hst : s ≤ t) :
    (periodicSobolevHnRestrict Lx Ly hrs).comp (periodicSobolevHnRestrict Lx Ly hst) =
      periodicSobolevHnRestrict Lx Ly (hrs.trans hst) := rfl

/-- Restricting the two Sobolev orders together preserves the zero initial trace. -/
def periodicHigherEnergyGraphRestrict (Lx Ly T : ℝ) {r s : ℕ} (h : r ≤ s) :
    periodicHigherEnergyGraph Lx Ly T s →L[ℝ] periodicHigherEnergyGraph Lx Ly T r := by
  let _ : CompleteSpace (periodicSobolevHn Lx Ly s) := completeSpace_periodicSobolevHn Lx Ly s
  let _ : CompleteSpace (periodicSobolevHn Lx Ly r) := completeSpace_periodicSobolevHn Lx Ly r
  refine Analysis.zeroTraceTimeGraphMap (μ := volume.restrict (Ioc 0 T))
    (periodicSobolevHnRestrict Lx Ly (Nat.le_add_right s 2))
    (periodicSobolevHnRestrict Lx Ly (Nat.le_add_right r 2)) 0
    (periodicSobolevHnRestrict Lx Ly (Nat.add_le_add_right h 2))
    (periodicSobolevHnRestrict Lx Ly h) ?_
  rw [periodicSobolevHnRestrict_comp, periodicSobolevHnRestrict_comp]

private def periodicHigherEnergyGraphDerivative (Lx Ly T : ℝ) (s : ℕ)
    (D : ∀ n : ℕ, periodicSobolevHn Lx Ly (n + 1) →L[ℝ] periodicSobolevHn Lx Ly n)
    (hD : (periodicSobolevHnRestrict Lx Ly (Nat.le_add_right s 2)).comp (D (s + 2)) =
      (D s).comp (periodicSobolevHnRestrict Lx Ly (Nat.le_add_right (s + 1) 2))) :
    periodicHigherEnergyGraph Lx Ly T (s + 1) →L[ℝ] periodicHigherEnergyGraph Lx Ly T s := by
  let E := periodicSobolevHn Lx Ly (s + 1)
  let F := periodicSobolevHn Lx Ly s
  let H := periodicSobolevHn Lx Ly (s + 3)
  let K := periodicSobolevHn Lx Ly (s + 2)
  let μ : Measure ℝ := volume.restrict (Ioc 0 T)
  exact @Analysis.zeroTraceTimeGraphMap E
    (inferInstanceAs (NormedAddCommGroup E)) (inferInstanceAs (NormedSpace ℝ E)) μ inferInstance inferInstance
    H K F (inferInstanceAs (NormedAddCommGroup H)) (inferInstanceAs (NormedSpace ℝ H))
    (inferInstanceAs (NormedAddCommGroup K)) (inferInstanceAs (NormedSpace ℝ K))
    (inferInstanceAs (NormedAddCommGroup F)) (inferInstanceAs (NormedSpace ℝ F))
    (completeSpace_periodicSobolevHn Lx Ly (s + 1)) (completeSpace_periodicSobolevHn Lx Ly s)
    (periodicSobolevHnRestrict Lx Ly (Nat.le_add_right (s + 1) 2))
    (periodicSobolevHnRestrict Lx Ly (Nat.le_add_right s 2)) 0 (D (s + 2)) (D s) hD

/-- Price differentiation of both Bochner coordinates preserves the zero
trace while lowering the spatial order by one. -/
def periodicHigherEnergyGraphDx (Lx Ly T : ℝ) (s : ℕ) :
    periodicHigherEnergyGraph Lx Ly T (s + 1) →L[ℝ] periodicHigherEnergyGraph Lx Ly T s :=
  periodicHigherEnergyGraphDerivative Lx Ly T s (periodicSobolevHnDx Lx Ly) (by
    apply ContinuousLinearMap.ext
    intro u
    apply Subtype.ext
    funext α
    rfl)

/-- Factor differentiation of both Bochner coordinates preserves the zero
trace while lowering the spatial order by one. -/
def periodicHigherEnergyGraphDy (Lx Ly T : ℝ) (s : ℕ) :
    periodicHigherEnergyGraph Lx Ly T (s + 1) →L[ℝ] periodicHigherEnergyGraph Lx Ly T s :=
  periodicHigherEnergyGraphDerivative Lx Ly T s (periodicSobolevHnDy Lx Ly) (by
    apply ContinuousLinearMap.ext
    intro u
    apply Subtype.ext
    funext α
    rfl)

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 2000000 in
/-- One step of the parabolic graph norm is controlled by the three lower
graphs obtained by restriction and by the two spatial derivatives. -/
theorem norm_periodicHigherEnergyGraph_succ_le (Lx Ly T : ℝ) (s : ℕ)
    (u : periodicHigherEnergyGraph Lx Ly T (s + 1)) :
    ‖u‖ ≤ ‖periodicHigherEnergyGraphRestrict Lx Ly T (Nat.le_succ s) u‖ +
      ‖periodicHigherEnergyGraphDx Lx Ly T s u‖ + ‖periodicHigherEnergyGraphDy Lx Ly T s u‖ := by
  let R := periodicHigherEnergyGraphRestrict Lx Ly T (Nat.le_succ s) u
  let X := periodicHigherEnergyGraphDx Lx Ly T s u
  let Y := periodicHigherEnergyGraphDy Lx Ly T s u
  change max ‖u.val.1‖ ‖u.val.2‖ ≤ ‖R‖ + ‖X‖ + ‖Y‖
  have v : ‖u.val.1‖ ≤ ‖R.val.1‖ + ‖X.val.1‖ + ‖Y.val.1‖ :=
    norm_periodicSobolevHn_succ_lp_le Lx Ly (s + 2) u.val.1
  have d : ‖u.val.2‖ ≤ ‖R.val.2‖ + ‖X.val.2‖ + ‖Y.val.2‖ :=
    norm_periodicSobolevHn_succ_lp_le Lx Ly s u.val.2
  exact max_le
    (v.trans (add_le_add (add_le_add (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)))
    (d.trans (add_le_add (add_le_add (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)))

end HigherEnergy

end
end DufetelleMath.MathematicalFinance
