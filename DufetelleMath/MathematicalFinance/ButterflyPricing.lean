/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Optimization.ButterflyExtrema
import DufetelleMath.MathematicalFinance.ButterflyForward
import DufetelleMath.MathematicalFinance.ButterflyColumns
import DufetelleMath.MathematicalFinance.OneFixingCellProjection
import DufetelleMath.MathematicalFinance.OneFixingHedge

/-!
# Price extrema for a finite butterfly description

The two local resource programs price a one-fixing payoff with exact grid
put prices. The description includes the measured piecewise-affine
fragments, the true one-sided rewards, and the projected baseline law.
-/

open MeasureTheory Set
open scoped BigOperators

namespace DufetelleMath.MathematicalFinance.OneFixingMarket

open DufetelleMath.Optimization

variable {K I J L : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype L] [MeasurableSpace L] [MeasurableSingletonClass L]

/-- The residual reward at a column is its selected payoff minus the chord at its two grid vertices. -/
noncomputable def butterflyReward (nodes : I → ℝ) (columns : J → ButterflyColumn I)
    (H : ℝ → ℝ) (atSide : J → ℝ) (j : J) : ℝ :=
  atSide j - ∑ i, (columns j).charge nodes i * H (nodes i)

/-- The two resource programs identify the physical price infimum and supremum for a
validated butterfly description. A lateral column describes a limit of physical prices. -/
theorem butterfly_price_extrema (market : OneFixingMarket K) (baseline : market.Law)
    (nodes : I → ℝ) (hinj : Function.Injective nodes) (hnode : ∀ i, 0 ≤ nodes i)
    (columns : J → ButterflyColumn I) (hinterior : ∀ j, (columns j).interior nodes)
    (hstrikes : ∀ j k, market.strikes k ≤ nodes (columns j).left ∨ nodes (columns j).right ≤ market.strikes k)
    (H anomaly : ℝ → ℝ) (hH : Integrable H (baseline.val : Measure ℝ)) (atSide : J → ℝ)
    (hr : ∀ j, (columns j).RewardLimit H (atSide j))
    (hpayoff : ∀ μ : market.Law, market.price μ H =
      market.price baseline H + ∫ x, anomaly x ∂(μ.val : Measure ℝ))
    (hat : I → ℝ → ℝ)
    (hhat : ∀ μ : market.Law, ∀ i, Integrable (hat i) (μ.val : Measure ℝ))
    (hcapacity : ∀ μ : market.Law, ∀ i,
      (∫ x, hat i x ∂(μ.val : Measure ℝ)) = (baseline.val : Measure ℝ).real {nodes i})
    (label : ℝ → L) (hlabel : Measurable label)
    (fragment : L → Option (ButterflyFragment J))
    (hlocal : ∀ μ : market.Law, ∀ᵐ x ∂(μ.val : Measure ℝ),
      match fragment (label x) with
      | none => anomaly x = 0 ∧ ∀ i, 0 ≤ hat i x
      | some p => x ∈ Icc p.lower p.upper ∧
          anomaly x = p.interpolate (butterflyReward nodes columns H atSide) x ∧
          ∀ i, p.interpolate (fun j => (columns j).charge nodes i) x ≤ hat i x) :
    let A (i : I) (j : J) := (columns j).charge nodes i
    let q (i : I) := (baseline.val : Measure ℝ).real {nodes i}
    let e := butterflyReward nodes columns H atSide
    let S := range fun μ : market.Law => market.price μ H
    sInf S = market.price baseline H - ButterflyBudget.value A q (fun j => -e j) ∧
      sSup S = market.price baseline H + ButterflyBudget.value A q e := by
  dsimp only
  apply ButterflyBudget.extrema_of_realization
  · intro j
    exact (columns j).charge_sum nodes
  · intro i
    exact measureReal_nonneg
  · intro μ
    obtain ⟨t, ht, hrows, hobj⟩ := ButterflyForward.exists_column_allocation label hlabel fragment
      (fun i j => (columns j).charge nodes i) (butterflyReward nodes columns H atSide)
      hat anomaly (hhat μ) (hlocal μ)
    exact ⟨t, ⟨ht, fun i => (hrows i).trans_eq (hcapacity μ i)⟩, (hpayoff μ).trans (congrArg _ hobj)⟩
  · intro t ht ε hε
    simp only [ButterflyBudget.region, Set.mem_ofPred, multiply, dot] at ht
    simpa [dot, butterflyReward, mul_comm] using ButterflyColumns.exists_realization_close
      market baseline nodes hinj hnode columns hinterior hstrikes t ht.1 ht.2 hH atSide hr hε

end DufetelleMath.MathematicalFinance.OneFixingMarket

namespace DufetelleMath.MathematicalFinance.OneFixingMarket

open DufetelleMath.Optimization

/-- Each active resource vertex is the middle strike of a triple of quoted strikes. -/
structure QuotedButterflyRows (I K : Type*) where
  left : I → K
  middle : I → K
  right : I → K

variable {K I J L : Type*} (market : OneFixingMarket K)

noncomputable def QuotedButterflyRows.capacity (grid : QuotedButterflyRows I K)
    (price : K → ℝ) (i : I) : ℝ :=
  (price (grid.right i) - price (grid.middle i)) /
      (market.strikes (grid.right i) - market.strikes (grid.middle i)) -
    (price (grid.middle i) - price (grid.left i)) /
      (market.strikes (grid.middle i) - market.strikes (grid.left i))

noncomputable def QuotedButterflyRows.hat (grid : QuotedButterflyRows I K) (i : I) : ℝ → ℝ :=
  putButterfly (market.strikes (grid.left i)) (market.strikes (grid.middle i))
    (market.strikes (grid.right i))

private theorem integral_of_exact_quote (μ : market.Law) (price : K → ℝ)
    (hquote : ∀ i, market.quotes i = ⟨some (price i), some (price i)⟩) (k : K) :
    ∫ x, putPayoff (market.strikes k) x ∂(μ.val : Measure ℝ) = price k := by
  have hh := μ.2.2.2.2 k
  rw [hquote] at hh
  exact le_antisymm hh.2 hh.1

theorem integral_hat_eq_capacity (μ : market.Law) (grid : QuotedButterflyRows I K) (price : K → ℝ)
    (hexact : ∀ k, market.quotes k = ⟨some (price k), some (price k)⟩) (i : I) :
    ∫ x, grid.hat market i x ∂(μ.val : Measure ℝ) = grid.capacity market price i := by
  unfold QuotedButterflyRows.hat QuotedButterflyRows.capacity
  rw [integral_putButterfly (μ.val : Measure ℝ) μ.2.2.1]
  simp only [market.integral_of_exact_quote μ price hexact]

private theorem integrable_hat (μ : market.Law) (grid : QuotedButterflyRows I K) (i : I) :
    Integrable (grid.hat market i) (μ.val : Measure ℝ) := by
  have hi (k : K) : Integrable (putPayoff (market.strikes k)) (μ.val : Measure ℝ) :=
    integrable_putPayoff μ.2.2.1 _
  exact (((hi (grid.right i)).sub (hi (grid.middle i))).div_const _).sub
    (((hi (grid.middle i)).sub (hi (grid.left i))).div_const _)

variable [Fintype K]

noncomputable def splineValue (g : StaticCertificate K) (putPrice : K → ℝ) : ℝ :=
  g.cash + g.slope * market.forward + dot g.position putPrice

private theorem exact_spline_price (μ : market.Law) (g : StaticCertificate K)
    (price : K → ℝ) (hexact : ∀ k, market.quotes k = ⟨some (price k), some (price k)⟩) :
    market.price μ (market.hedgeValue g) = market.splineValue g price := by
  have hi (k : K) : Integrable (putPayoff (market.strikes k)) (μ.val : Measure ℝ) :=
    integrable_putPayoff μ.2.2.1 _
  unfold OneFixingMarket.price hedgeValue splineValue
  rw [integral_staticHedge μ.2.2.1 hi,
    show (∫ x, id x ∂(μ.val : Measure ℝ)) = market.forward from μ.2.2.2.1]
  simp only [dot, market.integral_of_exact_quote μ price hexact]

variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype L] [MeasurableSpace L] [MeasurableSingletonClass L]

/-- At fixed grid puts, the residual price extrema are the two butterfly programs.
The geometry is supplied as a noninterfering grid of open cells and a measurable
fragment description of the payoff. The projected reference law and its
capacities are derived from any admissible law. -/
theorem exact_grid_butterfly_extrema (μ₀ : market.Law)
    (grid : QuotedButterflyRows I K) (putPrice : K → ℝ)
    (hexact : ∀ k, market.quotes k = ⟨some (putPrice k), some (putPrice k)⟩)
    (hinj : Function.Injective fun i => market.strikes (grid.middle i))
    (hnonneg : ∀ i, 0 ≤ market.strikes (grid.middle i))
    (htriple : ∀ i, market.strikes (grid.left i) < market.strikes (grid.middle i) ∧
                    market.strikes (grid.middle i) < market.strikes (grid.right i))
    (cells : List (ℝ × ℝ)) (horder : ∀ c ∈ cells, c.1 ≤ c.2)
    (hleft : ∀ c ∈ cells, 0 ≤ c.1)
    (hstrikes : ∀ c ∈ cells, ∀ k, market.strikes k ≤ c.1 ∨ c.2 ≤ market.strikes k)
    (hdisj : ∀ target ∈ cells, ∀ c ∈ cells, c = target ∨
      (Disjoint (Ioo target.1 target.2) (Ioo c.1 c.2) ∧ c.1 ∉ Ioo target.1 target.2 ∧
        c.2 ∉ Ioo target.1 target.2))
    (hcontains : ∀ i, (market.strikes (grid.left i), market.strikes (grid.middle i)) ∈ cells ∧
      (market.strikes (grid.middle i), market.strikes (grid.right i)) ∈ cells)
    (columns : J → ButterflyColumn I)
    (hinterior : ∀ j, (columns j).interior (fun i => market.strikes (grid.middle i)))
    (hcolumnCell : ∀ j, (market.strikes (grid.middle (columns j).left),
      market.strikes (grid.middle (columns j).right)) ∈ cells)
    (g : StaticCertificate K) (H : ℝ → ℝ) (hH : ∀ μ : market.Law, Integrable H (μ.val : Measure ℝ))
    (houtside : ∀ x, (∀ c ∈ cells, x ∉ Ioo c.1 c.2) → H x = market.hedgeValue g x)
    (atSide : J → ℝ) (hr : ∀ j, (columns j).RewardLimit H (atSide j))
    (label : ℝ → L) (hlabel : Measurable label)
    (fragment : L → Option (ButterflyFragment J))
    (hlocal : ∀ x, 0 ≤ x → match fragment (label x) with
      | none => H x - market.hedgeValue g x = 0 ∧ ∀ i, 0 ≤ grid.hat market i x
      | some p => x ∈ Icc p.lower p.upper ∧
          H x - market.hedgeValue g x =
            p.interpolate (butterflyReward (fun i => market.strikes (grid.middle i)) columns H atSide) x ∧
          ∀ i, p.interpolate (fun j => (columns j).charge (fun i => market.strikes (grid.middle i)) i) x ≤
            grid.hat market i x) :
    let nodes := fun i => market.strikes (grid.middle i)
    let A (i : I) (j : J) := (columns j).charge nodes i
    let q := grid.capacity market putPrice
    let e := butterflyReward nodes columns H atSide
    let S := range fun μ : market.Law => market.price μ H
    sInf S = market.splineValue g putPrice - ButterflyBudget.value A q (fun j => -e j) ∧
      sSup S = market.splineValue g putPrice + ButterflyBudget.value A q e := by
  let nodes := fun i => market.strikes (grid.middle i)
  let baseline := market.projectGrid μ₀ cells horder hleft hstrikes
  let anomaly := fun x => H x - market.hedgeValue g x
  have hS (μ : market.Law) : Integrable (market.hedgeValue g) (μ.val : Measure ℝ) :=
    integrable_staticHedge μ.2.2.1 (fun i => integrable_putPayoff μ.2.2.1 (market.strikes i))
      g.cash g.slope g.position
  have he (μ : market.Law) : (∫ x, anomaly x ∂(μ.val : Measure ℝ)) =
      market.price μ H - market.splineValue g putPrice := by
    have hh := integral_sub (hH μ) (hS μ)
    have hrep := market.exact_spline_price μ g putPrice hexact
    exact hh.trans (congrArg (fun q => market.price μ H - q) hrep)
  have heBaseline : (∫ x, anomaly x ∂(baseline.val : Measure ℝ)) = 0 :=
    market.projectGrid_price_eq_zero horder hleft hstrikes hdisj anomaly
      (fun x hx => sub_eq_zero.mpr (houtside x hx))
  have hbase : market.price baseline H = market.splineValue g putPrice :=
    sub_eq_zero.mp ((he baseline).symm.trans heBaseline)
  have hcap (i : I) : (baseline.val : Measure ℝ).real {nodes i} = grid.capacity market putPrice i := by
    have hmeasure : (baseline.val : Measure ℝ) = projectOpenCells (μ₀.val : Measure ℝ) cells := rfl
    obtain ⟨hlc, hrc⟩ := hcontains i
    have hLp := projectOpenCells_apply_zero (μ₀.val : Measure ℝ) _ (hdisj _ hlc) (Or.inl hlc)
    have hRp := projectOpenCells_apply_zero (μ₀.val : Measure ℝ) _ (hdisj _ hrc) (Or.inl hrc)
    rw [hmeasure]
    refine (projectOpenCells_atom_eq_putButterfly (htriple i).1 (htriple i).2 μ₀.2.2.1 horder
      ?_ hLp hRp).trans (market.integral_hat_eq_capacity μ₀ grid putPrice hexact i)
    intro c hc k hk
    simp only [mem_insert_iff, mem_singleton_iff] at hk
    rcases hk with rfl | rfl | rfl
    all_goals exact hstrikes c hc _
  have hres := market.butterfly_price_extrema baseline nodes hinj hnonneg columns hinterior
    (fun j k => hstrikes _ (hcolumnCell j) k) H anomaly (hH baseline) atSide hr
    (fun μ => by rw [he μ, hbase]; ring) (grid.hat market)
    (fun μ i => market.integrable_hat μ grid i)
    (fun μ i => (market.integral_hat_eq_capacity μ grid putPrice hexact i).trans (hcap i).symm)
    label hlabel fragment (fun μ => μ.2.1.mono hlocal)
  simpa only [hbase, hcap] using hres

end DufetelleMath.MathematicalFinance.OneFixingMarket
