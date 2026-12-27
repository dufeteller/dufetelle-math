/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.ButterflyBreakpointPayoff

/-! Rewards and affine fragments for several jumps and puts in a quote cell. -/

open Filter MeasureTheory Set
open scoped BigOperators Topology

namespace DufetelleMath.MathematicalFinance.ButterflyColumns.CellBreakpoint

open DufetelleMath.MeasureTheory

/-- The left value at any strike of an elementary threshold contract. -/
noncomputable def leftPayoff (kind : CellBreakpoint) (z x : ℝ) : ℝ :=
  match kind with
  | .jump h => if z < x then h else 0
  | .put h => h * putPayoff z x

/-- The left value agrees with the actual left limit of the contract. -/
theorem tendsto_payoff_left (kind : CellBreakpoint) (z x : ℝ) :
    Tendsto (kind.payoff z) (𝓝[<] x) (𝓝 (kind.leftPayoff z x)) := by
  cases kind with
  | jump h =>
    by_cases hz : z < x
    · have hnear : ∀ᶠ t in 𝓝[<] x, z < t :=
        eventually_nhdsWithin_of_eventually_nhds (Ioi_mem_nhds hz)
      simpa only [leftPayoff, ite_eq_left hz] using
        (tendsto_const_nhds (x := h) (f := 𝓝[<] x)).congr'
          (hnear.mono (fun t ht => by simp [payoff, ht.le]))
    · have hnear : ∀ᶠ t in 𝓝[<] x, t < x := self_mem_nhdsWithin
      simpa only [leftPayoff, ite_eq_right hz] using
        (tendsto_const_nhds (x := (0 : ℝ)) (f := 𝓝[<] x)).congr'
          (hnear.mono (fun t ht => by simp [payoff, not_le.mpr (ht.trans_le (le_of_not_gt hz))]))
  | put h =>
    have hc : Continuous (fun t => h * putPayoff z t) := by unfold putPayoff; fun_prop
    exact hc.continuousWithinAt

/-- On a subinterval containing no threshold in its interior, the contract
interpolates the actual lower value and the lateral upper value. -/
theorem payoff_affine_between (kind : CellBreakpoint) {z l r x : ℝ}
    (hlr : l < r) (hz : z ≤ l ∨ r ≤ z) (hx : x ∈ Ico l r) :
    kind.payoff z x = lowerAtomMass l r 1 x * kind.payoff z l + upperAtomMass l r 1 x * kind.leftPayoff z r := by
  have hr : r - l ≠ 0 := sub_ne_zero.mpr hlr.ne'
  cases kind with
  | jump h =>
    rcases hz with hz | hz
    · simp [payoff, leftPayoff, hz, hz.trans hx.1, hz.trans_lt hlr, lowerAtomMass]
      ring
    · simp [payoff, leftPayoff, not_le.mpr (hx.2.trans_le hz),
        not_le.mpr (hlr.trans_le hz), not_lt.mpr hz]
  | put h =>
    rcases hz with hz | hz
    · simp [payoff, leftPayoff, putPayoff, max_eq_right (sub_nonpos.mpr (hz.trans hx.1)),
        max_eq_right (sub_nonpos.mpr hz), max_eq_right (sub_nonpos.mpr (hz.trans hlr.le))]
    · simp only [payoff, leftPayoff, putPayoff, max_eq_left (sub_nonneg.mpr (hx.2.le.trans hz)),
        max_eq_left (sub_nonneg.mpr (hlr.le.trans hz)), max_eq_left (sub_nonneg.mpr hz),
        lowerAtomMass, upperAtomMass, ite_eq_right hlr.ne]
      field_simp [hr]
      ring

/-- Finite portfolios of puts and jumps have true left limits at every
fragment endpoint, including coincident jumps. -/
theorem tendsto_sum_payoff_left {J : Type*} [Fintype J] (kind : J → CellBreakpoint)
    (point : J → ℝ) (x : ℝ) :
    Tendsto (fun t => ∑ j, (kind j).payoff (point j) t) (𝓝[<] x)
      (𝓝 (∑ j, (kind j).leftPayoff (point j) x)) :=
  tendsto_finsetSum _ (fun j _ => (kind j).tendsto_payoff_left (point j) x)

/-- Between two consecutive portfolio thresholds, the actual left reward
and the lateral right reward give the affine fragment of the summed payoff. -/
theorem sum_payoff_affine_between {J : Type*} [Fintype J] (kind : J → CellBreakpoint)
    (point : J → ℝ) {l r x : ℝ} (hlr : l < r)
    (hpoint : ∀ j, point j ≤ l ∨ r ≤ point j) (hx : x ∈ Ico l r) :
    (∑ j, (kind j).payoff (point j) x) =
      lowerAtomMass l r 1 x * (∑ j, (kind j).payoff (point j) l) +
        upperAtomMass l r 1 x * (∑ j, (kind j).leftPayoff (point j) r) := by
  simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => (kind j).payoff_affine_between hlr (hpoint j) hx


/-- The subinterval for a point is selected by the nearest thresholds.
The lower endpoint includes equality, as the jump payoff does. -/
def adjacentBreakpoints {α : Type*} [LinearOrder α] (thresholds : Finset α) (l r x : α) : α × α :=
  ((insert l (thresholds.filter (· ≤ x))).max' (by simp),
    (insert r (thresholds.filter (x < ·))).min' (by simp))

/-- Every point of the original cell lies in the selected subinterval, and
no threshold lies strictly between its endpoints. -/
theorem adjacentBreakpoints_spec {α : Type*} [LinearOrder α]
    (thresholds : Finset α) {l r x : α} (hx : x ∈ Ico l r) :
    let t := adjacentBreakpoints thresholds l r x
    x ∈ Ico t.1 t.2 ∧ l ≤ t.1 ∧ t.2 ≤ r ∧
      (∀ z ∈ thresholds, z ≤ t.1 ∨ t.2 ≤ z) := by
  intro t
  let S := insert l (thresholds.filter (· ≤ x))
  let U := insert r (thresholds.filter (x < ·))
  have hs : S.Nonempty := ⟨l, Finset.mem_insert_self _ _⟩
  have hu : U.Nonempty := ⟨r, Finset.mem_insert_self _ _⟩
  have hₗ : S.max' hs ≤ x := by
    have hh := S.max'_mem hs
    simp only [S, Finset.mem_insert, Finset.mem_filter] at hh
    exact hh.elim (fun h => h.symm ▸ hx.1) And.right
  have hᵣ : x < U.min' hu := by
    have hh := U.min'_mem hu
    simp only [U, Finset.mem_insert, Finset.mem_filter] at hh
    exact hh.elim (fun h => h.symm ▸ hx.2) And.right
  change (x ∈ Ico (S.max' hs) (U.min' hu)) ∧ l ≤ S.max' hs ∧ U.min' hu ≤ r ∧ _
  refine ⟨⟨hₗ,hᵣ⟩, S.le_max' l (Finset.mem_insert_self _ _),
    U.min'_le r (Finset.mem_insert_self _ _), ?_⟩
  intro z hz
  by_cases h : z ≤ x
  · exact Or.inl (S.le_max' z (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hz,h⟩)))
  · exact Or.inr (U.min'_le z (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hz,lt_of_not_ge h⟩)))


/-- The selected endpoints take values in the finite set of candidate fragments. -/
theorem adjacentBreakpoints_mem_candidates {α : Type*} [LinearOrder α]
    (thresholds : Finset α) (l r x : α) :
    let t := adjacentBreakpoints thresholds l r x
    t.1 ∈ insert l thresholds ∧ t.2 ∈ insert r thresholds := by
  intro t
  constructor
  · exact Finset.insert_subset_insert l (Finset.filter_subset (· ≤ x) thresholds) (Finset.max'_mem _ (by simp))
  · exact Finset.insert_subset_insert r (Finset.filter_subset (x < ·) thresholds) (Finset.min'_mem _ (by simp))

private theorem adjacentBreakpoints_insert {α : Type*} [LinearOrder α]
    (thresholds : Finset α) (p l r x : α) :
    let t := adjacentBreakpoints thresholds l r x
    adjacentBreakpoints (insert p thresholds) l r x =
      (if p ≤ x then max p t.1 else t.1, if x < p then min p t.2 else t.2) := by
  intro t
  apply Prod.ext
  · change (insert l ((insert p thresholds).filter (· ≤ x))).max' (by simp) = _
    by_cases h : p ≤ x
    · simp [t,adjacentBreakpoints,Finset.filter_insert,h,Finset.insert_comm l p]
    · simp [t,adjacentBreakpoints,Finset.filter_insert,h]
  · change (insert r ((insert p thresholds).filter (x < ·))).min' (by simp) = _
    by_cases h : x < p
    · simp [t,adjacentBreakpoints,Finset.filter_insert,h,Finset.insert_comm r p]
    · simp [t,adjacentBreakpoints,Finset.filter_insert,h]

/-- The finite selector gives a measurable pair of fragment endpoints. -/
theorem measurable_adjacentBreakpoints (thresholds : Finset ℝ) (l r : ℝ) :
    Measurable (adjacentBreakpoints thresholds l r) := by
  classical
  induction thresholds using Finset.induction_on with
  | empty =>
    have he : adjacentBreakpoints (∅ : Finset ℝ) l r = fun _ => (l,r) := by
      funext x
      simp [adjacentBreakpoints]
    rw [he]
    exact measurable_const
  | @insert p thresholds hp ih =>
    change Measurable (fun x => adjacentBreakpoints (insert p thresholds) l r x)
    simp_rw [adjacentBreakpoints_insert]
    exact (Measurable.ite measurableSet_Ici (measurable_const.max ih.fst) ih.fst).prodMk
      (Measurable.ite measurableSet_Iio (measurable_const.min ih.snd) ih.snd)

/-- A finite input portfolio determines its affine fragment at each cell price. -/
theorem sum_payoff_affine_on_selected_fragment {J : Type*} [Fintype J]
    (kind : J → CellBreakpoint) (point : J → ℝ) {l r x : ℝ} (hx : x ∈ Ico l r) :
    let t := adjacentBreakpoints (Finset.univ.image point) l r x
    (∑ j, (kind j).payoff (point j) x) =
      lowerAtomMass t.1 t.2 1 x * (∑ j, (kind j).payoff (point j) t.1) +
        upperAtomMass t.1 t.2 1 x * (∑ j, (kind j).leftPayoff (point j) t.2) := by
  intro t
  obtain ⟨ht,_,_,hp⟩ := adjacentBreakpoints_spec (Finset.univ.image point) hx
  exact sum_payoff_affine_between kind point (ht.1.trans_lt ht.2)
    (fun j => hp _ (Finset.mem_image_of_mem point (Finset.mem_univ j))) ht


/-- The selected fragment of the residual after removing an affine grid hedge
uses the same two endpoint columns as the portfolio itself. -/
theorem sum_payoff_sub_affine_on_selected_fragment {J : Type*} [Fintype J]
    (kind : J → CellBreakpoint) (point : J → ℝ) (cash slope : ℝ) {l r x : ℝ} (hx : x ∈ Ico l r) :
    let t := adjacentBreakpoints (Finset.univ.image point) l r x
    (∑ j, (kind j).payoff (point j) x) - (cash + slope*x) =
      lowerAtomMass t.1 t.2 1 x * ((∑ j, (kind j).payoff (point j) t.1) - (cash+slope*t.1)) +
        upperAtomMass t.1 t.2 1 x * ((∑ j, (kind j).leftPayoff (point j) t.2) - (cash+slope*t.2)) := by
  intro t
  have ht : x ∈ Ico t.1 t.2 := (adjacentBreakpoints_spec (Finset.univ.image point) hx).1
  let a := lowerAtomMass t.1 t.2 1 x
  let b := upperAtomMass t.1 t.2 1 x
  have hs : a + b = 1 := atomMass_sum _ _ _ _
  have hm : t.1 * a + t.2 * b = x := atomMass_moment
    (by simpa only [mul_one] using ht.1) (by simpa only [mul_one] using ht.2.le)
  have he : a*(cash+slope*t.1) + b*(cash+slope*t.2) = cash+slope*x := by
    calc
      _ = cash*(a+b) + slope*(t.1*a+t.2*b) := by ring
      _ = _ := by rw [hs,hm,mul_one]
  rw [show (∑ j, (kind j).payoff (point j) x) = a * (∑ j, (kind j).payoff (point j) t.1) +
    b * (∑ j, (kind j).leftPayoff (point j) t.2) from sum_payoff_affine_on_selected_fragment kind point hx, ← he]
  change _ = a * _ + b * _
  ring

end DufetelleMath.MathematicalFinance.ButterflyColumns.CellBreakpoint
