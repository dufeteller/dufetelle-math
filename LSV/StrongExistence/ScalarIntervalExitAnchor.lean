/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.ScalarIntervalExit

/-! Initial localization at an anchor that stays fixed during interval exhaustion. -/

open Filter MeasureTheory Set

set_option autoImplicit false

namespace LSV

/-- An initial point outside the localization interval is moved to the anchor.
The translation is inactive on every path with positive exit time. -/
noncomputable def scalarIntervalAnchorShift (l r a x : ℝ) : ℝ := by
  classical
  exact if x ∈ Icc l r then 0 else a-x

theorem scalarIntervalAnchorShift_measurable (l r a : ℝ) :
    Measurable (scalarIntervalAnchorShift l r a) := by
  unfold scalarIntervalAnchorShift
  exact measurable_const.ite measurableSet_Icc (measurable_const.sub measurable_id)

theorem scalarIntervalExit_anchor_path {T : ℝ} (hT : 0 ≤ T) {l r a : ℝ} (ha : a ∈ Icc l r)
    (X : C(Icc (0 : ℝ) T,ℝ)) :
    let t₀ : Icc (0 : ℝ) T := ⟨0,le_rfl,hT⟩
    let u := scalarIntervalExit hT l r X
    let z := scalarIntervalAnchorShift l r a (X t₀)
    (0 < u.val → z = 0) ∧ (∀ t, X (min t u)+z ∈ Icc l r) ∧
      (∀ t < u, X t+z ∈ Ioo l r) ∧
      (X t₀ ∈ Icc l r → u.val < T → X u+z=l ∨ X u+z=r) := by
  intro t₀ u z
  by_cases hx : X t₀ ∈ Icc l r
  · have hz : z = 0 := ite_eq_left hx
    obtain ⟨hRange,hExit,hInterior⟩ := scalarIntervalExit_path hT l r X hx
    exact ⟨fun _ => hz, fun t => by simpa only [hz,add_zero] using hRange t,
      fun t ht => by simpa only [hz,add_zero] using hInterior t ht,
      fun _ hu => by simpa only [hz,add_zero] using hExit hu⟩
  · have hU : u = t₀ := scalarIntervalExit_eq_zero_of_initial_notMem hT l r X hx
    have hz : X t₀ + z = a := by
      rw [show z = a-X t₀ from ite_eq_right hx]
      ring
    refine ⟨fun ht => ?_, fun t => ?_, fun t ht => ?_, fun h => (hx h).elim⟩
    · rw [hU] at ht
      exact (lt_irrefl (0 : ℝ) ht).elim
    · rwa [hU,min_eq_right (show t₀ ≤ t from t.prop.1),hz]
    · rw [hU] at ht
      exact ((not_lt_of_ge (show t₀ ≤ t from t.prop.1)) ht).elim

/-- The anchor replaces an out-of-range entrance by one fixed positive value,
so both inverse and first moments have localization-independent initial budgets. -/
theorem scalarIntervalAnchorShift_moment_le {l r a x p : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x) :
    let x' := x+scalarIntervalAnchorShift l r a x
    x' ≤ x+a ∧ (x')^(-p) ≤ x^(-p)+a^(-p) := by
  intro x'
  by_cases h : x ∈ Icc l r
  · have he : x' = x := by simp only [x',scalarIntervalAnchorShift,ite_eq_left h,add_zero]
    rw [he]
    exact ⟨le_add_of_nonneg_right ha,le_add_of_nonneg_right (Real.rpow_nonneg ha _)⟩
  · have he : x' = a := by simp only [x',scalarIntervalAnchorShift,ite_eq_right h]; ring
    rw [he]
    exact ⟨le_add_of_nonneg_left hx,le_add_of_nonneg_left (Real.rpow_nonneg hx _)⟩

end LSV
