/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.ButterflyPricing
import DufetelleMath.MathematicalFinance.ButterflyMultipleBreakpoints

/-! Exact fragments for cells with finitely many knots and discontinuous payoffs. -/

open Filter MeasureTheory Set
open scoped Topology

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.MeasureTheory ButterflyColumns.CellBreakpoint

/-- An active open cell, allowing any finite number of interior knots. -/
structure LocalButterflyCell {I : Type*} (nodes : I → ℝ) where
  left : I
  right : I
  ordered : nodes left < nodes right
  knots : Finset ℝ
  interior : ∀ z ∈ knots, z ∈ Ioo (nodes left) (nodes right)

namespace LocalButterflyCell

variable {I : Type*} {nodes : I → ℝ} (cell : LocalButterflyCell nodes)

/-- At every knot retain the left limit, point value and right limit. -/
abbrev Column := (↥cell.knots) × Fin 3

/-- The finite choice of a knot or a fragment between successive knots. -/
abbrev Label := Sum (↥cell.knots) (Option (↥cell.knots) × Option (↥cell.knots))

def column (j : cell.Column) : ButterflyColumn I :=
  ⟨cell.left, cell.right, j.1, if j.2 = 0 then .left else if j.2 = 1 then .point else .right⟩

theorem column_interior (j : cell.Column) : (cell.column j).interior nodes :=
  cell.interior j.1 j.1.property

/-- Decode both open intervals and exact knot points into the existing
column interpolant. The grid vertices have no residual reward. -/
def fragment : cell.Label → ButterflyFragment cell.Column
  | .inl z => ⟨z, z, some (z, 1), none⟩
  | .inr (l, r) => ⟨l.elim (nodes cell.left) Subtype.val, r.elim (nodes cell.right) Subtype.val,
      l.map (fun z => (z, 2)), r.map (fun z => (z, 0))⟩

private noncomputable def knotIndex (z : ℝ) : Option (↥cell.knots) := by
  classical
  exact if h : z ∈ cell.knots then some ⟨z,h⟩ else none

private theorem measurable_knotIndex [MeasurableSpace (Option (↥cell.knots))] :
    Measurable cell.knotIndex := by
  apply measurable_to_countable'
  intro a
  cases a with
  | none =>
    have h : cell.knotIndex ⁻¹' {none} = (↑cell.knots : Set ℝ)ᶜ := by
      ext x
      by_cases h : x ∈ cell.knots <;> simp [knotIndex,h]
    rw [h]
    exact cell.knots.finite_toSet.measurableSet.compl
  | some z =>
    have h : cell.knotIndex ⁻¹' {some z} = {(z : ℝ)} := by
      ext x
      by_cases h : x ∈ cell.knots
      · simp [knotIndex,h,Subtype.ext_iff]
      · have hn : x ≠ (z : ℝ) := fun he => h (he.symm ▸ z.property)
        simp [knotIndex,h,hn]
    rw [h]
    exact measurableSet_singleton _

/-- Select the exact point column at a knot, and the adjacent lateral
columns throughout every open fragment. -/
noncomputable def label (x : ℝ) : cell.Label :=
  match cell.knotIndex x with
  | some z => .inl z
  | none =>
    let t := adjacentBreakpoints cell.knots (nodes cell.left) (nodes cell.right) x
    .inr (cell.knotIndex t.1, cell.knotIndex t.2)

/-- The fragment label is measurable for the finite discrete target. -/
theorem measurable_label [MeasurableSpace cell.Label] : Measurable cell.label := by
  let : MeasurableSpace (Option (↥cell.knots)) := ⊤
  let : MeasurableSingletonClass (Option (↥cell.knots)) := ⟨fun _ => trivial⟩
  have hK := cell.measurable_knotIndex
  let t := adjacentBreakpoints cell.knots (nodes cell.left) (nodes cell.right)
  have ht : Measurable t := measurable_adjacentBreakpoints _ _ _
  let point (q : Option (↥cell.knots)) : cell.Label := q.elim (.inr (none, none)) Sum.inl
  have hP := (measurable_of_countable point).comp hK
  have hI := (measurable_of_countable (Sum.inr : _ → cell.Label)).comp
    ((hK.comp ht.fst).prodMk (hK.comp ht.snd))
  have he : cell.label = (↑cell.knots : Set ℝ).piecewise
      (point ∘ cell.knotIndex) (fun x => Sum.inr (cell.knotIndex (t x).1, cell.knotIndex (t x).2)) := by
    funext x
    classical
    by_cases h : x ∈ cell.knots <;> simp [label,knotIndex,h,point,t]
  rw [he]
  exact hP.piecewise cell.knots.finite_toSet.measurableSet hI

/-- At a knot the selected fragment uses its actual isolated value. -/
theorem interpolate_at_knot (reward : cell.Column → ℝ) (z : ↥cell.knots) :
    (cell.fragment (cell.label z)).interpolate reward z = reward (z, 1) := by
  classical
  simp [label,knotIndex,z.property,fragment,ButterflyFragment.interpolate,lowerAtomMass,upperAtomMass]

private theorem lowerEndpoint_eq (x : ℝ) :
    let t := adjacentBreakpoints cell.knots (nodes cell.left) (nodes cell.right) x
    (cell.knotIndex t.1).elim (nodes cell.left) Subtype.val = t.1 := by
  intro t
  have h := (adjacentBreakpoints_mem_candidates cell.knots (nodes cell.left) (nodes cell.right) x).1
  change t.1 ∈ insert (nodes cell.left) cell.knots at h
  classical
  by_cases hz : t.1 ∈ cell.knots
  · simp [knotIndex,hz]
  · simpa [knotIndex,hz,eq_comm] using (Finset.mem_insert.mp h).resolve_right hz

private theorem upperEndpoint_eq (x : ℝ) :
    let t := adjacentBreakpoints cell.knots (nodes cell.left) (nodes cell.right) x
    (cell.knotIndex t.2).elim (nodes cell.right) Subtype.val = t.2 := by
  intro t
  have h := (adjacentBreakpoints_mem_candidates cell.knots (nodes cell.left) (nodes cell.right) x).2
  change t.2 ∈ insert (nodes cell.right) cell.knots at h
  classical
  by_cases hz : t.2 ∈ cell.knots
  · simp [knotIndex,hz]
  · simpa [knotIndex,hz,eq_comm] using (Finset.mem_insert.mp h).resolve_right hz

/-- An interior point lies within its selected fragment, with endpoints
in the original closed cell. -/
theorem fragment_spec {x : ℝ} (hx : x ∈ Ioo (nodes cell.left) (nodes cell.right)) :
    let p := cell.fragment (cell.label x)
    x ∈ Icc p.lower p.upper ∧ nodes cell.left ≤ p.lower ∧ p.upper ≤ nodes cell.right := by
  classical
  by_cases h : x ∈ cell.knots
  · simp [label,knotIndex,h,fragment,hx.1.le,hx.2.le]
  let t := adjacentBreakpoints cell.knots (nodes cell.left) (nodes cell.right) x
  have ht := adjacentBreakpoints_spec cell.knots (show x ∈ Ico (nodes cell.left) (nodes cell.right) from ⟨hx.1.le,hx.2⟩)
  rw [show cell.label x = .inr (cell.knotIndex t.1, cell.knotIndex t.2) by simp [label,knotIndex,h,t]]
  dsimp only [fragment]
  rw [cell.lowerEndpoint_eq x, cell.upperEndpoint_eq x]
  exact ⟨⟨ht.1.1,ht.1.2.le⟩,ht.2.1,ht.2.2.1⟩

/-- The fragment's endpoint labels are consistent with the original
cell and use the physical knot coordinates. -/
theorem fragment_columns (label : cell.Label) :
    let p := cell.fragment label
    (∀ j, p.leftColumn = some j → (cell.column j).point = p.lower) ∧
      (∀ j, p.rightColumn = some j → (cell.column j).point = p.upper) := by
  rcases label with z | ⟨l,r⟩
  · constructor
    · intro j h
      change some (z, 1) = some j at h
      rw [← Option.some.inj h]
      rfl
    · intro j h
      cases h
  · constructor
    · intro j h
      cases l with
      | none => cases h
      | some z =>
        change some (z, 2) = some j at h
        rw [← Option.some.inj h]
        rfl
    · intro j h
      cases r with
      | none => cases h
      | some z =>
        change some (z, 0) = some j at h
        rw [← Option.some.inj h]
        rfl

/-- Endpoint charges give a valid capacity bound on the entire fragment
for every affine, nonnegative capacity function on the original cell. -/
theorem fragment_charge_le [DecidableEq I] (label : cell.Label) {x a b : ℝ} (i : I)
    (hx : x ∈ Icc (cell.fragment label).lower (cell.fragment label).upper)
    (hl : nodes cell.left ≤ (cell.fragment label).lower)
    (hr : (cell.fragment label).upper ≤ nodes cell.right)
    (h₀ : ∀ y ∈ Icc (nodes cell.left) (nodes cell.right), 0 ≤ a + b*y)
    (hcharge : ∀ j, (cell.column j).charge nodes i ≤ a + b*(cell.column j).point) :
    (cell.fragment label).interpolate (fun j => (cell.column j).charge nodes i) x ≤ a + b*x := by
  let p := cell.fragment label
  have hab := hx.1.trans hx.2
  have hc := cell.fragment_columns label
  refine p.interpolate_le_affine hx ?_ ?_
  · cases he : p.leftColumn with
    | none => exact h₀ _ ⟨hl,hab.trans hr⟩
    | some j => simpa only [Option.elim_some, hc.1 j he] using hcharge j
  · cases he : p.rightColumn with
    | none => exact h₀ _ ⟨hl.trans hab,hr⟩
    | some j => simpa only [Option.elim_some, hc.2 j he] using hcharge j

/-- The point value and the two lateral limits of a piecewise affine
residual determine its payoff on every fragment. -/
theorem fragment_reward_of_piecewise_affine (e : ℝ → ℝ) (reward : cell.Column → ℝ)
    (hpoint : ∀ z : ↥cell.knots, e z = reward (z, 1))
    (hleft : ∀ z : ↥cell.knots, Tendsto e (𝓝[<] (z : ℝ)) (𝓝 (reward (z, 0))))
    (hright : ∀ z : ↥cell.knots, Tendsto e (𝓝[>] (z : ℝ)) (𝓝 (reward (z, 2))))
    (hfirst : Tendsto e (𝓝[>] nodes cell.left) (𝓝 0))
    (hlast : Tendsto e (𝓝[<] nodes cell.right) (𝓝 0))
    (hpiece : ∀ l ∈ insert (nodes cell.left) cell.knots, ∀ r ∈ insert (nodes cell.right) cell.knots,
      l < r → (∀ z ∈ cell.knots, z ≤ l ∨ r ≤ z) → ∃ a b, ∀ y ∈ Ioo l r, e y = a + b*y)
    {x : ℝ} (hx : x ∈ Ioo (nodes cell.left) (nodes cell.right)) :
    e x = (cell.fragment (cell.label x)).interpolate reward x := by
  classical
  by_cases h : x ∈ cell.knots
  · exact (hpoint ⟨x,h⟩).trans (cell.interpolate_at_knot reward ⟨x,h⟩).symm
  let t := adjacentBreakpoints cell.knots (nodes cell.left) (nodes cell.right) x
  have ht := adjacentBreakpoints_spec cell.knots (show x ∈ Ico (nodes cell.left) (nodes cell.right) from ⟨hx.1.le,hx.2⟩)
  obtain ⟨htl,htr⟩ := adjacentBreakpoints_mem_candidates cell.knots (nodes cell.left) (nodes cell.right) x
  change t.1 ∈ insert (nodes cell.left) cell.knots at htl
  change t.2 ∈ insert (nodes cell.right) cell.knots at htr
  have hlx : t.1 < x := lt_of_le_of_ne ht.1.1 fun he => by
    rw [he] at htl
    exact (Finset.mem_insert.mp htl).elim (fun hh => hx.1.ne hh.symm) h
  have hxr : x < t.2 := ht.1.2
  have hlt := hlx.trans hxr
  obtain ⟨a,b,hab⟩ := hpiece t.1 htl t.2 htr hlt ht.2.2.2
  have ha₁ : Tendsto e (𝓝[>] t.1) (𝓝 (a + b*t.1)) := by
    have hh : Tendsto (fun y : ℝ => a + b*y) (𝓝[>] t.1) (𝓝 (a+b*t.1)) :=
      ((continuous_const.add (continuous_const.mul continuous_id)).continuousAt (x := t.1)).continuousWithinAt
    apply hh.congr'
    filter_upwards [Ioo_mem_nhdsGT hlt] with y hy
    exact (hab y hy).symm
  have ha₂ : Tendsto e (𝓝[<] t.2) (𝓝 (a + b*t.2)) := by
    have hh : Tendsto (fun y : ℝ => a + b*y) (𝓝[<] t.2) (𝓝 (a+b*t.2)) :=
      ((continuous_const.add (continuous_const.mul continuous_id)).continuousAt (x := t.2)).continuousWithinAt
    apply hh.congr'
    filter_upwards [Ioo_mem_nhdsLT hlt] with y hy
    exact (hab y hy).symm
  let p := cell.fragment (.inr (cell.knotIndex t.1, cell.knotIndex t.2))
  have hpl : p.lower = t.1 := cell.lowerEndpoint_eq x
  have hpr : p.upper = t.2 := cell.upperEndpoint_eq x
  have hpL : p.leftColumn.elim 0 reward = a + b*p.lower := by
    rw [hpl]
    change ((cell.knotIndex t.1).map (fun z => (z, 2))).elim 0 reward = _
    by_cases hs : t.1 ∈ cell.knots
    · simpa only [knotIndex,dite_eq_left hs, Option.map_some, Option.elim_some] using
        tendsto_nhds_unique (hright ⟨t.1,hs⟩) ha₁
    · have he := (Finset.mem_insert.mp htl).resolve_right hs
      have hh : Tendsto e (𝓝[>] t.1) (𝓝 0) := he.symm ▸ hfirst
      simpa only [knotIndex,dite_eq_right hs, Option.map_none, Option.elim_none] using tendsto_nhds_unique hh ha₁
  have hpR : p.rightColumn.elim 0 reward = a + b*p.upper := by
    rw [hpr]
    change ((cell.knotIndex t.2).map (fun z => (z, 0))).elim 0 reward = _
    by_cases hs : t.2 ∈ cell.knots
    · simpa only [knotIndex,dite_eq_left hs, Option.map_some, Option.elim_some] using
        tendsto_nhds_unique (hleft ⟨t.2,hs⟩) ha₂
    · have he := (Finset.mem_insert.mp htr).resolve_right hs
      have hh : Tendsto e (𝓝[<] t.2) (𝓝 0) := he.symm ▸ hlast
      simpa only [knotIndex,dite_eq_right hs, Option.map_none, Option.elim_none] using tendsto_nhds_unique hh ha₂
  have hp : x ∈ Icc p.lower p.upper := by rw [hpl,hpr]; exact ⟨hlx.le,hxr.le⟩
  rw [show cell.label x = .inr (cell.knotIndex t.1,cell.knotIndex t.2) by simp [label,knotIndex,h,t]]
  exact (hab x ⟨hlx,hxr⟩).trans (p.interpolate_affine hp hpL hpR).symm

end LocalButterflyCell

namespace OneFixingMarket

variable {I K : Type*} (market : OneFixingMarket K) (grid : QuotedButterflyRows I K)

private theorem put_affineOn_quote_cell {L R k : ℝ} (hk : k ≤ L ∨ R ≤ k) :
    ∃ a b : ℝ, ∀ x ∈ Icc L R, putPayoff k x = a + b*x := by
  rcases hk with hk | hk
  · refine ⟨0,0,fun x hx => ?_⟩
    simp [putPayoff, max_eq_right (sub_nonpos.mpr (hk.trans hx.1))]
  · refine ⟨k,-1,fun x hx => ?_⟩
    rw [putPayoff,max_eq_left (sub_nonneg.mpr (hx.2.trans hk))]
    ring

/-- The hat of every row is affine across any closed cell with no quoted
strike in the open interior. -/
theorem QuotedButterflyRows.hat_affineOn_quote_cell (i : I) {L R : ℝ}
    (hk : ∀ k, market.strikes k ≤ L ∨ R ≤ market.strikes k) :
    ∃ a b : ℝ, ∀ x ∈ Icc L R, grid.hat market i x = a + b*x := by
  obtain ⟨al,bl,hl⟩ := put_affineOn_quote_cell (hk (grid.left i))
  obtain ⟨am,bm,hm⟩ := put_affineOn_quote_cell (hk (grid.middle i))
  obtain ⟨ar,br,hr⟩ := put_affineOn_quote_cell (hk (grid.right i))
  let dl := market.strikes (grid.middle i) - market.strikes (grid.left i)
  let dr := market.strikes (grid.right i) - market.strikes (grid.middle i)
  refine ⟨(ar-am)/dr - (am-al)/dl, (br-bm)/dr - (bm-bl)/dl, fun x hx => ?_⟩
  unfold QuotedButterflyRows.hat putButterfly
  rw [hl x hx,hm x hx,hr x hx]
  change ((ar+br*x)-(am+bm*x))/dr - ((am+bm*x)-(al+bl*x))/dl = _
  simp only [div_eq_mul_inv]
  ring

/-- Ordered consecutive vanilla rows give the Kronecker values of their
butterfly hats at all interior quoted vertices. -/
theorem QuotedButterflyRows.hat_at_grid_node [DecidableEq I] (i j : I)
    (hinj : Function.Injective fun u => market.strikes (grid.middle u))
    (hl : market.strikes (grid.left i) < market.strikes (grid.middle i))
    (hr : market.strikes (grid.middle i) < market.strikes (grid.right i))
    (hL : market.strikes (grid.middle j) ≤ market.strikes (grid.left i) ∨
      market.strikes (grid.middle i) ≤ market.strikes (grid.middle j))
    (hR : market.strikes (grid.middle j) ≤ market.strikes (grid.middle i) ∨
      market.strikes (grid.right i) ≤ market.strikes (grid.middle j)) :
    grid.hat market i (market.strikes (grid.middle j)) = (if i = j then 1 else 0) := by
  unfold QuotedButterflyRows.hat
  rw [putButterfly_eq_hat hl hr]
  by_cases hij : i = j
  · subst j
    simp [hl.not_ge, sub_ne_zero.mpr hl.ne']
  · rw [ite_eq_right hij]
    have hne : market.strikes (grid.middle i) ≠ market.strikes (grid.middle j) :=
      fun h => hij (hinj h)
    rcases hne.lt_or_gt with h | h
    · have hj := hR.resolve_left h.not_ge
      rw [ite_eq_right (not_le.mpr (hl.trans h)), ite_eq_right h.not_ge]
      rcases eq_or_lt_of_le hj with he | he
      · simp [he]
      · rw [ite_eq_right he.not_ge]
    · rw [ite_eq_left (hL.resolve_right h.not_ge)]

/-- A column consumes exactly the quoted butterfly hat evaluated at its
knot, including rows that do not occur in the column. -/
theorem QuotedButterflyRows.column_charge_eq_hat [DecidableEq I] (i : I)
    (cell : LocalButterflyCell fun j => market.strikes (grid.middle j)) (j : cell.Column)
    (ha : ∀ k, market.strikes k ≤ market.strikes (grid.middle cell.left) ∨
      market.strikes (grid.middle cell.right) ≤ market.strikes k)
    (hn : ∀ u : I, grid.hat market i (market.strikes (grid.middle u)) = if i = u then 1 else 0) :
    (cell.column j).charge (fun k => market.strikes (grid.middle k)) i =
      grid.hat market i (cell.column j).point := by
  let nodes := fun k => market.strikes (grid.middle k)
  let l := nodes cell.left
  let r := nodes cell.right
  let z := (cell.column j).point
  have hz : z ∈ Icc l r := ⟨(cell.column_interior j).1.le,(cell.column_interior j).2.le⟩
  obtain ⟨a,b,h⟩ := grid.hat_affineOn_quote_cell market i ha
  let w := lowerAtomMass l r 1 z
  let u := upperAtomMass l r 1 z
  have hs : w + u = 1 := atomMass_sum l r 1 z
  have hm : l*w + r*u = z := atomMass_moment (by simpa using hz.1) (by simpa using hz.2)
  have hl := h l ⟨le_rfl,hz.1.trans hz.2⟩
  have hr := h r ⟨hz.1.trans hz.2,le_rfl⟩
  change grid.hat market i (nodes cell.left) = a + b*l at hl
  change grid.hat market i (nodes cell.right) = a + b*r at hr
  rw [hn cell.left] at hl
  rw [hn cell.right] at hr
  change (if i = cell.left then w else 0) + (if i = cell.right then u else 0) = _
  have e (p : Prop) [Decidable p] (v : ℝ) : (if p then v else 0) = v * (if p then 1 else 0) := by
    split_ifs <;> simp
  rw [h z hz, e (i = cell.left) w, e (i = cell.right) u, hl, hr]
  linear_combination a*hs + b*hm

/-- The three types of columns at arbitrarily many knots give a valid
local charge budget for the original quoted grid. -/
theorem QuotedButterflyRows.local_fragment_charge_le_hat [DecidableEq I] (i : I)
    (cell : LocalButterflyCell fun j => market.strikes (grid.middle j)) {x : ℝ}
    (hx : x ∈ Ioo (market.strikes (grid.middle cell.left)) (market.strikes (grid.middle cell.right)))
    (ha : ∀ k, market.strikes k ≤ market.strikes (grid.middle cell.left) ∨
      market.strikes (grid.middle cell.right) ≤ market.strikes k)
    (hL : market.strikes (grid.left i) < market.strikes (grid.middle i))
    (hR : market.strikes (grid.middle i) < market.strikes (grid.right i))
    (hn : ∀ u : I, grid.hat market i (market.strikes (grid.middle u)) = if i = u then 1 else 0) :
    (cell.fragment (cell.label x)).interpolate
        (fun j => (cell.column j).charge (fun k => market.strikes (grid.middle k)) i) x ≤
      grid.hat market i x := by
  obtain ⟨a,b,h⟩ := grid.hat_affineOn_quote_cell market i ha
  obtain ⟨hxp, hlp, hrp⟩ := cell.fragment_spec hx
  rw [h x ⟨hx.1.le,hx.2.le⟩]
  apply cell.fragment_charge_le _ i hxp hlp hrp
  · intro y hy
    rw [← h y hy]
    exact putButterfly_nonneg hL hR y
  · intro j
    rw [grid.column_charge_eq_hat market i cell j ha hn,
      h _ ⟨(cell.column_interior j).1.le,(cell.column_interior j).2.le⟩]

end OneFixingMarket
end DufetelleMath.MathematicalFinance
