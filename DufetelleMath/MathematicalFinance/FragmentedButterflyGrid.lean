/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.ButterflyLocalFragments
import Foundations.Optimization.ButterflyRationalOptimum

/-! The butterfly price programs for a portfolio with arbitrarily many finite knots. -/

open Filter MeasureTheory Set
open scoped BigOperators Topology

namespace DufetelleMath.MathematicalFinance.OneFixingMarket

open DufetelleMath.MeasureTheory DufetelleMath.Optimization

/-- The projected vanilla grid and its active payoff cells. Two neighboring
active cells may share a butterfly vertex. -/
structure FragmentedButterflyGrid {K : Type*} (market : OneFixingMarket K) (I C : Type*) where
  rows : QuotedButterflyRows I K
  cells : List (ℝ × ℝ)
  active : C → LocalButterflyCell (fun i => market.strikes (rows.middle i))
  node_injective : Function.Injective fun i => market.strikes (rows.middle i)
  node_nonnegative : ∀ i, 0 ≤ market.strikes (rows.middle i)
  ordered_triples : ∀ i, market.strikes (rows.left i) < market.strikes (rows.middle i) ∧
    market.strikes (rows.middle i) < market.strikes (rows.right i)
  cells_ordered : ∀ c ∈ cells, c.1 ≤ c.2
  cells_nonnegative : ∀ c ∈ cells, 0 ≤ c.1
  strikes_outside : ∀ c ∈ cells, ∀ k, market.strikes k ≤ c.1 ∨ c.2 ≤ market.strikes k
  disjoint_cells : ∀ target ∈ cells, ∀ c ∈ cells, c = target ∨
    (Disjoint (Ioo target.1 target.2) (Ioo c.1 c.2) ∧ c.1 ∉ Ioo target.1 target.2 ∧
      c.2 ∉ Ioo target.1 target.2)
  contains_triples : ∀ i, (market.strikes (rows.left i), market.strikes (rows.middle i)) ∈ cells ∧
    (market.strikes (rows.middle i), market.strikes (rows.right i)) ∈ cells
  active_mem : ∀ c, (market.strikes (rows.middle (active c).left),
    market.strikes (rows.middle (active c).right)) ∈ cells
  active_injective : Function.Injective fun c =>
    (market.strikes (rows.middle (active c).left), market.strikes (rows.middle (active c).right))

namespace FragmentedButterflyGrid

variable {K I C : Type*} {market : OneFixingMarket K} (G : FragmentedButterflyGrid market I C)

def nodes (i : I) : ℝ := market.strikes (G.rows.middle i)
def left (c : C) : ℝ := G.nodes (G.active c).left
def right (c : C) : ℝ := G.nodes (G.active c).right

abbrev Column := Σ c : C, (G.active c).Column
abbrev Label := Option (Σ c : C, (G.active c).Label)

def column (j : G.Column) : ButterflyColumn I := (G.active j.1).column j.2

private theorem active_disjoint {c d : C} (h : c ≠ d) :
    Disjoint (Ioo (G.left c) (G.right c)) (Ioo (G.left d) (G.right d)) := by
  rcases G.disjoint_cells _ (G.active_mem c) _ (G.active_mem d) with he | hd
  · exact (h (G.active_injective he.symm)).elim
  · exact hd.1

/-- Decode the global fragment and use the same column numbering in every
row of the finite optimization problem. -/
def fragment : G.Label → Option (ButterflyFragment G.Column)
  | none => none
  | some ⟨c,v⟩ =>
    let p := (G.active c).fragment v
    some ⟨p.lower, p.upper, p.leftColumn.map (Sigma.mk c), p.rightColumn.map (Sigma.mk c)⟩

noncomputable def label (x : ℝ) : G.Label := by
  classical
  exact if h : ∃ c, x ∈ Ioo (G.left c) (G.right c) then
    some ⟨h.choose, (G.active h.choose).label x⟩ else none

private theorem label_of_mem {x : ℝ} {c : C} (h : x ∈ Ioo (G.left c) (G.right c)) :
    G.label x = some ⟨c,(G.active c).label x⟩ := by
  classical
  unfold label
  have he : ∃ d, x ∈ Ioo (G.left d) (G.right d) := ⟨c,h⟩
  rw [dite_eq_left he]
  have hc : he.choose = c := by
    by_contra hn
    exact (Set.disjoint_left.mp (G.active_disjoint hn)) he.choose_spec h
  exact congrArg (fun d => (some ⟨d, (G.active d).label x⟩ : G.Label)) hc

private theorem measurable_label [Fintype C] [MeasurableSpace G.Label] : Measurable G.label := by
  apply measurable_to_countable'
  intro a
  cases a with
  | none =>
    have he : G.label ⁻¹' {none} = (⋃ c, Ioo (G.left c) (G.right c))ᶜ := by
      ext x
      classical
      simp [label]
    rw [he]
    exact (MeasurableSet.iUnion fun _ => measurableSet_Ioo).compl
  | some j =>
    obtain ⟨c,v⟩ := j
    have he : G.label ⁻¹' {some ⟨c,v⟩} =
        Ioo (G.left c) (G.right c) ∩ ((G.active c).label ⁻¹' {v}) := by
      ext x
      change G.label x = some ⟨c,v⟩ ↔ _
      classical
      constructor
      · intro hx
        have h : x ∈ Ioo (G.left c) (G.right c) := by
          unfold label at hx
          split at hx
          · rename_i he
            have hc := congrArg Sigma.fst (Option.some.inj hx)
            change he.choose = c at hc
            exact hc ▸ he.choose_spec
          · simp at hx
        refine ⟨h,?_⟩
        rw [G.label_of_mem h] at hx
        simpa using (Option.some.inj hx)
      · rintro ⟨h,hv⟩
        have hv' : (G.active c).label x = v := hv
        rw [G.label_of_mem h,hv']
    rw [he]
    let : MeasurableSpace (G.active c).Label := ⊤
    exact measurableSet_Ioo.inter ((G.active c).measurable_label (by trivial))

private theorem local_interpolate (f : G.Column → ℝ) (c : C) (v : (G.active c).Label) (x : ℝ) :
    let p := (G.active c).fragment v
    let q : ButterflyFragment G.Column :=
      ⟨p.lower, p.upper, p.leftColumn.map (Sigma.mk c), p.rightColumn.map (Sigma.mk c)⟩
    q.interpolate f x = p.interpolate (fun j => f ⟨c,j⟩) x := by
  intro p q
  unfold ButterflyFragment.interpolate
  change lowerAtomMass p.lower p.upper 1 x * (p.leftColumn.map (Sigma.mk c)).elim 0 f +
      upperAtomMass p.lower p.upper 1 x * (p.rightColumn.map (Sigma.mk c)).elim 0 f = _
  cases p.leftColumn <;> cases p.rightColumn <;> rfl

variable [Fintype K] [Fintype I] [DecidableEq I]

private theorem side_eq_residual (g : StaticCertificate K) (H : ℝ → ℝ) (atSide : G.Column → ℝ)
    (hOutside : ∀ x, (∀ c, x ∉ Ioo (G.left c) (G.right c)) → H x = market.hedgeValue g x)
    (j : G.Column) :
    butterflyReward G.nodes G.column H atSide j = atSide j - market.hedgeValue g (G.column j).point := by
  unfold butterflyReward
  congr 1
  have he (i : I) : H (G.nodes i) = market.hedgeValue g (G.nodes i) := by
    apply hOutside
    intro c hc
    rcases G.strikes_outside _ (G.active_mem c) (G.rows.middle i) with h | h
    · exact hc.1.not_ge h
    · exact hc.2.not_ge h
  simp_rw [he]
  let l := G.left j.1
  let r := G.right j.1
  let z := (G.column j).point
  have hz : z ∈ Icc l r := ⟨((G.active j.1).column_interior j.2).1.le,
    ((G.active j.1).column_interior j.2).2.le⟩
  have ha : ∃ a b : ℝ, ∀ x ∈ Icc l r, market.hedgeValue g x = a + b*x := by
    let k (i : K) := if market.strikes i ≤ l then 0 else market.strikes i
    let s (i : K) : ℝ := if market.strikes i ≤ l then 0 else -1
    refine ⟨g.cash + ∑ i, g.position i * k i, g.slope + ∑ i, g.position i * s i, fun x hx => ?_⟩
    have hp (i : K) : putPayoff (market.strikes i) x = k i + s i*x := by
      by_cases hh : market.strikes i ≤ l
      · simp [k,s,hh,putPayoff,max_eq_right (sub_nonpos.mpr (hh.trans hx.1))]
      · have hh' := (G.strikes_outside _ (G.active_mem j.1) i).resolve_left hh
        rw [putPayoff,max_eq_left (sub_nonneg.mpr (hx.2.trans hh'))]
        simp [k,s,hh,sub_eq_add_neg]
    simp only [hedgeValue,staticHedge,id_eq,hp,mul_add,add_mul,Finset.sum_add_distrib,
      Finset.sum_mul,mul_assoc]
    ring
  obtain ⟨a,b,h⟩ := ha
  rw [(G.column j).charge_sum_mul]
  change lowerAtomMass l r 1 z * market.hedgeValue g l +
    upperAtomMass l r 1 z * market.hedgeValue g r = market.hedgeValue g z
  rw [h l ⟨le_rfl,hz.1.trans hz.2⟩, h r ⟨hz.1.trans hz.2,le_rfl⟩, h z hz]
  have hsum := atomMass_sum l r 1 z
  have hmoment : l * lowerAtomMass l r 1 z + r * upperAtomMass l r 1 z = z :=
    atomMass_moment (by simpa using hz.1) (by simpa using hz.2)
  change lowerAtomMass l r 1 z * (a+b*l) + upperAtomMass l r 1 z * (a+b*r) = a+b*z
  linear_combination a*hsum + b*hmoment

/-- A payoff affine between consecutive knots in each open active cell
has the physical extrema of the two vertex-capacity programs. The grid
knots are continuous and the interior knots can have isolated values and
separate lateral limits. -/
theorem exact_price_extrema [Fintype C] (μ₀ : market.Law)
    (putPrice : K → ℝ) (hexact : ∀ k, market.quotes k = ⟨some (putPrice k), some (putPrice k)⟩)
    (g : StaticCertificate K) (H : ℝ → ℝ) (hH : ∀ μ : market.Law, Integrable H (μ.val : Measure ℝ))
    (hOutside : ∀ x, (∀ c, x ∉ Ioo (G.left c) (G.right c)) → H x = market.hedgeValue g x)
    (hCont : ∀ i, ContinuousAt H (G.nodes i))
    (atSide : G.Column → ℝ) (hSide : ∀ j, (G.column j).RewardLimit H (atSide j))
    (hPiece : ∀ c, ∀ l ∈ insert (G.left c) (G.active c).knots,
      ∀ r ∈ insert (G.right c) (G.active c).knots, l < r →
        (∀ z ∈ (G.active c).knots, z ≤ l ∨ r ≤ z) →
        ∃ a b, ∀ y ∈ Ioo l r, H y - market.hedgeValue g y = a + b*y) :
    let A (i : I) (j : G.Column) := (G.column j).charge G.nodes i
    let q := G.rows.capacity market putPrice
    let e := butterflyReward G.nodes G.column H atSide
    let S := range fun μ : market.Law => market.price μ H
    sInf S = market.splineValue g putPrice - ButterflyBudget.value A q (fun j => -e j) ∧
      sSup S = market.splineValue g putPrice + ButterflyBudget.value A q e := by
  classical
  let : MeasurableSpace G.Label := ⊤
  let : MeasurableSingletonClass G.Label := ⟨fun _ => trivial⟩
  refine market.exact_grid_butterfly_extrema μ₀ G.rows putPrice hexact G.node_injective G.node_nonnegative
    G.ordered_triples G.cells G.cells_ordered G.cells_nonnegative G.strikes_outside G.disjoint_cells G.contains_triples
    G.column (fun j => (G.active j.1).column_interior j.2) (fun j => G.active_mem j.1) g H hH
    (fun x hx => hOutside _ (fun c => hx _ (G.active_mem c))) atSide hSide G.label G.measurable_label G.fragment ?_
  intro x _
  by_cases hx : ∃ c, x ∈ Ioo (G.left c) (G.right c)
  · obtain ⟨c, hc⟩ := hx
    rw [G.label_of_mem hc]
    let cell := G.active c
    let p := cell.fragment (cell.label x)
    change x ∈ Icc p.lower p.upper ∧ _
    refine ⟨(cell.fragment_spec hc).1, ?_, ?_⟩
    · rw [G.local_interpolate _ c _ x]
      let e := fun x => H x - market.hedgeValue g x
      let reward (j : cell.Column) := butterflyReward G.nodes G.column H atSide ⟨c,j⟩
      have hg : Continuous (market.hedgeValue g) := by
        unfold hedgeValue staticHedge putPayoff
        fun_prop
      have hn (i : I) : e (G.nodes i) = 0 := by
        apply sub_eq_zero.mpr
        refine hOutside _ (fun d hd => ?_)
        rcases G.strikes_outside _ (G.active_mem d) (G.rows.middle i) with h | h
        · exact hd.1.not_ge h
        · exact hd.2.not_ge h
      have hlim (i : I) : ContinuousAt e (G.nodes i) := (hCont i).sub hg.continuousAt
      apply cell.fragment_reward_of_piecewise_affine e reward
      · intro z
        change H z - market.hedgeValue g z = reward (z, 1)
        rw [show reward (z,1) = _ from G.side_eq_residual g H atSide hOutside ⟨c,(z,1)⟩]
        have h := hSide ⟨c,(z,1)⟩
        simpa [column,LocalButterflyCell.column,ButterflyColumn.RewardLimit] using h
      · intro z
        rw [show reward (z,0) = _ from G.side_eq_residual g H atSide hOutside ⟨c,(z,0)⟩]
        have : Tendsto H (𝓝[<] (z : ℝ)) (𝓝 (atSide ⟨c,(z,0)⟩)) := by
          simpa [column,LocalButterflyCell.column,ButterflyColumn.RewardLimit] using hSide ⟨c,(z,0)⟩
        exact this.sub hg.continuousAt.continuousWithinAt
      · intro z
        rw [show reward (z,2) = _ from G.side_eq_residual g H atSide hOutside ⟨c,(z,2)⟩]
        have : Tendsto H (𝓝[>] (z : ℝ)) (𝓝 (atSide ⟨c,(z,2)⟩)) := by
          simpa [column,LocalButterflyCell.column,ButterflyColumn.RewardLimit] using hSide ⟨c,(z,2)⟩
        exact this.sub hg.continuousAt.continuousWithinAt
      · change Tendsto e (𝓝[>] G.nodes cell.left) (𝓝 0)
        rw [← hn cell.left]
        exact (hlim cell.left).continuousWithinAt
      · change Tendsto e (𝓝[<] G.nodes cell.right) (𝓝 0)
        rw [← hn cell.right]
        exact (hlim cell.right).continuousWithinAt
      · exact hPiece c
      · exact hc
    · intro i
      rw [G.local_interpolate _ c _ x]
      refine G.rows.local_fragment_charge_le_hat market i cell hc (G.strikes_outside _ (G.active_mem c))
        (G.ordered_triples i).1 (G.ordered_triples i).2 fun u => ?_
      exact G.rows.hat_at_grid_node market i u G.node_injective (G.ordered_triples i).1 (G.ordered_triples i).2
        (G.strikes_outside _ (G.contains_triples i).1 (G.rows.middle u))
        (G.strikes_outside _ (G.contains_triples i).2 (G.rows.middle u))
  · rw [show G.label x = none by rw [label, dite_eq_right hx]]
    exact ⟨sub_eq_zero.mpr (hOutside x (not_exists.mp hx)),
      fun i => putButterfly_nonneg (G.ordered_triples i).1 (G.ordered_triples i).2 x⟩

omit [Fintype K] in
/-- For rational representations of the vertex charges and capacities,
both signs of the rational reward admit verified primal and dual certificates. -/
theorem exists_verified_optima [Fintype C] (μ₀ : market.Law)
    (putPrice : K → ℝ) (hexact : ∀ k, market.quotes k = ⟨some (putPrice k), some (putPrice k)⟩)
    (A : I → G.Column → ℚ) (q : I → ℚ) (e : G.Column → ℚ)
    (hA : ∀ i j, (A i j : ℝ) = (G.column j).charge G.nodes i)
    (hq : ∀ i, (q i : ℝ) = G.rows.capacity market putPrice i) :
    (∃ x y, ButterflyBudget.verifyOptimum A q (fun j => -e j) x y = true) ∧
      (∃ x y, ButterflyBudget.verifyOptimum A q e x y = true) := by
  classical
  have hCol (j : G.Column) : (∑ i, A i j) = 1 := by
    have h : (∑ i, (A i j : ℝ)) = 1 := by
      simp_rw [hA]
      exact (G.column j).charge_sum G.nodes
    exact_mod_cast h
  have hCap (i : I) : 0 ≤ q i := by
    have hh : 0 ≤ (q i : ℝ) := by
      rw [hq, ← market.integral_hat_eq_capacity μ₀ G.rows putPrice hexact i]
      exact integral_nonneg (putButterfly_nonneg (G.ordered_triples i).1 (G.ordered_triples i).2)
    exact_mod_cast hh
  exact ⟨ButterflyBudget.exists_verified_optimum A q (fun j => -e j) hCol hCap,
    ButterflyBudget.exists_verified_optimum A q e hCol hCap⟩

end FragmentedButterflyGrid
end DufetelleMath.MathematicalFinance.OneFixingMarket
