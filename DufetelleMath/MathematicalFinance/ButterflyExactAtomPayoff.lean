import DufetelleMath.MathematicalFinance.ButterflyAtomicMaximum

/-! Atom payoffs on exact-price grids and their fixed-price maximum. -/

open MeasureTheory Set
open scoped BigOperators

namespace DufetelleMath.MathematicalFinance.OneFixingMarket

open DufetelleMath.Optimization ButterflyColumns

variable {I J K : Type*} [Fintype I] [DecidableEq I] [Fintype J]

/-- The nonnegative weighted point contracts in V13, equation (16). -/
noncomputable def atomicPayoff (point weight : J → ℝ) (x : ℝ) : ℝ :=
  ∑ j, ({point j} : Set ℝ).indicator (fun _ => weight j) x

theorem integral_atomicPayoff (μ : Measure ℝ) [IsFiniteMeasure μ] (point weight : J → ℝ) :
    ∫ x, atomicPayoff point weight x ∂μ = ∑ j, weight j * μ.real {point j} := by
  unfold atomicPayoff
  rw [integral_finsetSum _ (fun j _ => (integrable_const _).indicator (measurableSet_singleton _))]
  apply Finset.sum_congr rfl
  intro j _
  rw [integral_indicator_const _ (measurableSet_singleton _), smul_eq_mul, mul_comm]

omit [Fintype I] in
private theorem hat_weights (market : OneFixingMarket K) (grid : QuotedButterflyRows I K)
    (c : ButterflyColumn I)
    (htriple : ∀ i, market.strikes (grid.left i) < market.strikes (grid.middle i) ∧
      market.strikes (grid.middle i) < market.strikes (grid.right i))
    (hinterior : c.interior (fun i => market.strikes (grid.middle i)))
    (hneighbor : market.strikes (grid.right c.left) = market.strikes (grid.middle c.right) ∧
      market.strikes (grid.left c.right) = market.strikes (grid.middle c.left)) :
    let nodes := fun i => market.strikes (grid.middle i)
    c.charge nodes c.left = grid.hat market c.left c.point ∧
      c.charge nodes c.right = grid.hat market c.right c.point := by
  let nodes := fun i => market.strikes (grid.middle i)
  obtain ⟨hl, hr⟩ := c.charge_endpoints nodes hinterior
  have hw : c.point - nodes c.left + (nodes c.right - c.point) = nodes c.right - nodes c.left := by ring
  dsimp only
  constructor
  · change c.charge nodes c.left = putButterfly _ _ _ c.point
    rw [putButterfly_eq_hat (htriple c.left).1 (htriple c.left).2, hneighbor.1, hl, hw]
    rw [ite_eq_right (not_le_of_gt ((htriple c.left).1.trans hinterior.1)),
      ite_eq_right (not_le_of_gt hinterior.1), ite_eq_left hinterior.2.le]
  · change c.charge nodes c.right = putButterfly _ _ _ c.point
    rw [putButterfly_eq_hat (htriple c.right).1 (htriple c.right).2, hneighbor.2, hr, hw]
    rw [ite_eq_right (not_le_of_gt hinterior.1), ite_eq_left hinterior.2.le]

/-- On any feasible exact-price grid the supremum of the weighted atomic
payoff is attained. It equals the sum of the independent four-strike caps. -/
theorem exact_grid_maximum_atom_payoff (market : OneFixingMarket K) (μ₀ : market.Law)
    (grid : QuotedButterflyRows I K) (price : K → ℝ)
    (hexact : ∀ k, market.quotes k = ⟨some (price k), some (price k)⟩)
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
    (hneighbor : ∀ j,
      market.strikes (grid.right (columns j).left) = market.strikes (grid.middle (columns j).right) ∧
      market.strikes (grid.left (columns j).right) = market.strikes (grid.middle (columns j).left))
    (hseparate : ∀ j k, j ≠ k → Disjoint ({(columns j).left, (columns j).right} : Set I)
      {(columns k).left, (columns k).right})
    (weight : J → ℝ) (hweight : ∀ j, 0 ≤ weight j) :
    let nodes := fun i => market.strikes (grid.middle i)
    IsGreatest (range fun μ : market.Law => market.price μ (atomicPayoff (fun j => (columns j).point) weight))
      (∑ j, weight j * individualMass nodes (grid.capacity market price) (columns j)) := by
  let nodes := fun i => market.strikes (grid.middle i)
  let baseline := market.projectGrid μ₀ cells horder hleft hstrikes
  have hcap (i : I) : (baseline.val : Measure ℝ).real {nodes i} = grid.capacity market price i := by
    change (projectOpenCells (μ₀.val : Measure ℝ) cells).real {nodes i} = _
    obtain ⟨hlc, hrc⟩ := hcontains i
    have hl := projectOpenCells_apply_zero (μ₀.val : Measure ℝ) _ (hdisj _ hlc) (Or.inl hlc)
    have hr := projectOpenCells_apply_zero (μ₀.val : Measure ℝ) _ (hdisj _ hrc) (Or.inl hrc)
    refine (projectOpenCells_atom_eq_putButterfly (htriple i).1 (htriple i).2 μ₀.2.2.1 horder
      ?_ hl hr).trans (market.integral_hat_eq_capacity μ₀ grid price hexact i)
    intro c hc k hk
    simp only [mem_insert_iff, mem_singleton_iff] at hk
    rcases hk with rfl | rfl | rfl
    all_goals exact hstrikes c hc _
  let pointColumns : J → ButterflyColumn I := fun j => { columns j with side := .point }
  have hquotes (j : J) (k : K) :
      market.strikes k ≤ nodes (pointColumns j).left ∨ nodes (pointColumns j).right ≤ market.strikes k := by
    have hc := (hcontains (columns j).left).2
    rw [(hneighbor j).1] at hc
    exact hstrikes _ hc k
  have hi (μ : market.Law) (i : I) : Integrable (grid.hat market i) (μ.val : Measure ℝ) := by
    have hp (k : K) := integrable_putPayoff μ.2.2.1 (market.strikes k)
    exact (((hp (grid.right i)).sub (hp (grid.middle i))).div_const _).sub
      (((hp (grid.middle i)).sub (hp (grid.left i))).div_const _)
  have hn (i : I) (x : ℝ) : 0 ≤ grid.hat market i x :=
    putButterfly_nonneg (htriple i).1 (htriple i).2 x
  have hw (j : J) := hat_weights market grid (pointColumns j) htriple (hinterior j) (hneighbor j)
  obtain ⟨ν, hν, hbound⟩ := exists_maximum_atoms market baseline nodes hinj hnonneg pointColumns hinterior hquotes
    (fun _ => rfl) hseparate (grid.hat market) hn hi
    (fun μ i => (market.integral_hat_eq_capacity μ grid price hexact i).trans (hcap i).symm)
    (fun j => ⟨(hw j).1.le, (hw j).2.le⟩)
  have he (j : J) : individualMass nodes (fun i => (baseline.val : Measure ℝ).real {nodes i}) (pointColumns j) =
      individualMass nodes (grid.capacity market price) (columns j) := by
    simp only [individualMass, pointColumns, hcap]
  refine ⟨⟨ν, ?_⟩, ?_⟩
  · simp only [OneFixingMarket.price, integral_atomicPayoff]
    exact Finset.sum_congr rfl fun j _ => congrArg (weight j * ·) ((hν j).trans (he j))
  · rintro _ ⟨μ, rfl⟩
    simp only [OneFixingMarket.price, integral_atomicPayoff]
    exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ((hbound μ j).trans_eq (he j)) (hweight j)

end DufetelleMath.MathematicalFinance.OneFixingMarket
