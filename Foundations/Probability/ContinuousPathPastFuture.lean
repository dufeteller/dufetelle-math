/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.Topology.ContinuousMap.Algebra

/-! Measurable past/future coordinates for continuous vector paths. -/

open Set
open scoped Topology

set_option autoImplicit false

namespace LSV

abbrev VectorPath (T : ℝ) := C(Icc (0 : ℝ) T, ℝ × ℝ)

/-- The past path is constant from the split time onward. -/
def PastVectorPaths {T : ℝ} (t : Icc (0 : ℝ) T) :=
  {p : VectorPath T // ∀ u, t ≤ u → p u = p t}

/-- Future increments vanish up to and including the split time. -/
def FutureVectorPaths {T : ℝ} (t : Icc (0 : ℝ) T) :=
  {f : VectorPath T // ∀ u, u ≤ t → f u = 0}

instance {T : ℝ} (t : Icc (0 : ℝ) T) : MeasurableSpace (PastVectorPaths t) :=
  inferInstanceAs (MeasurableSpace {p : VectorPath T // ∀ u, t ≤ u → p u = p t})

instance {T : ℝ} (t : Icc (0 : ℝ) T) : MeasurableSpace (FutureVectorPaths t) :=
  inferInstanceAs (MeasurableSpace {f : VectorPath T // ∀ u, u ≤ t → f u = 0})

/-- Stop the path at `t`. -/
def vectorPathStop {T : ℝ} (t : Icc (0 : ℝ) T) (w : VectorPath T) : VectorPath T :=
  w.comp ⟨fun u => min u t, by fun_prop⟩

@[simp] theorem vectorPathStop_apply {T : ℝ} (t u : Icc (0 : ℝ) T)
    (w : VectorPath T) : vectorPathStop t w u = w (min u t) := rfl

/-- Future path of increments, taken to be zero before `t`. -/
def vectorPathFuture {T : ℝ} (t : Icc (0 : ℝ) T) (w : VectorPath T) : VectorPath T :=
  w - vectorPathStop t w

@[simp] theorem vectorPathFuture_apply {T : ℝ} (t u : Icc (0 : ℝ) T)
    (w : VectorPath T) : vectorPathFuture t w u = w (max u t) - w t := by
  change w u - w (min u t) = _
  rcases le_total u t with h | h
  · simp [min_eq_left h, max_eq_right h]
  · simp [min_eq_right h, max_eq_left h]

@[fun_prop] theorem continuous_vectorPathStop {T : ℝ} (t : Icc (0 : ℝ) T) :
    Continuous (vectorPathStop t) := ContinuousMap.continuous_precomp _

@[fun_prop] theorem continuous_vectorPathFuture {T : ℝ} (t : Icc (0 : ℝ) T) :
    Continuous (vectorPathFuture t) := continuous_id.sub (continuous_vectorPathStop t)

/-- Stopping and taking future increments gives invertible measurable
coordinates on the supported path spaces. The inverse adds the two paths. -/
def vectorPathPastFutureEquiv {T : ℝ} (t : Icc (0 : ℝ) T) :
    VectorPath T ≃ᵐ PastVectorPaths t × FutureVectorPaths t where
  toFun w := (⟨vectorPathStop t w, by intro u h; simp [min_eq_right h]⟩,
    ⟨vectorPathFuture t w, by intro u h; simp [max_eq_right h]⟩)
  invFun v := v.1.val + v.2.val
  left_inv w := add_sub_cancel (vectorPathStop t w) w
  right_inv v := by
    have hstop : vectorPathStop t (v.1.val + v.2.val) = v.1.val := by
      ext u : 1
      rw [vectorPathStop_apply, ContinuousMap.add_apply, v.2.property _ (min_le_right _ _), add_zero]
      rcases le_total u t with h | h
      · rw [min_eq_left h]
      · rw [min_eq_right h, v.1.property _ h]
    apply Prod.ext
    · exact Subtype.ext hstop
    · apply Subtype.ext
      change v.1.val + v.2.val - vectorPathStop t (v.1.val + v.2.val) = v.2.val
      rw [hstop, add_sub_cancel_left]
  measurable_toFun :=
    (continuous_vectorPathStop t).measurable.subtype_mk.prodMk
      (continuous_vectorPathFuture t).measurable.subtype_mk
  measurable_invFun := by
    exact (measurable_subtype_coe.comp measurable_fst).add
      (measurable_subtype_coe.comp measurable_snd)

/-- Carry the initial state along with the stopped noise. -/
def vectorInputPastFutureEquiv {E : Type*} [MeasurableSpace E] {T : ℝ}
    (t : Icc (0 : ℝ) T) :
    E × VectorPath T ≃ᵐ (E × PastVectorPaths t) × FutureVectorPaths t :=
  ((MeasurableEquiv.refl E).prodCongr (vectorPathPastFutureEquiv t)).trans
    MeasurableEquiv.prodAssoc.symm

end LSV
