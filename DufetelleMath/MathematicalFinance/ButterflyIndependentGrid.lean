import DufetelleMath.MathematicalFinance.ButterflyExactReveal
import DufetelleMath.MathematicalFinance.ButterflyBreakpointPayoff

/-! Measurable affine fragments for the separated threshold cells of Corollary 54.2. -/

open Filter MeasureTheory Set
open scoped BigOperators Topology

namespace DufetelleMath.MathematicalFinance.OneFixingMarket

open DufetelleMath.MeasureTheory DufetelleMath.Optimization ButterflyColumns

/-- The finite vanilla grid and its disjoint active cells. Each active cell
has the two neighboring quoted strikes needed by its butterfly resources. -/
structure IndependentGrid {K : Type*} (market : OneFixingMarket K) (I J : Type*) where
  rows : QuotedButterflyRows I K
  cells : List (ℝ × ℝ)
  column : J → ButterflyColumn I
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
  interior : ∀ j, (column j).interior fun i => market.strikes (rows.middle i)
  neighbors : ∀ j,
    market.strikes (rows.right (column j).left) = market.strikes (rows.middle (column j).right) ∧
    market.strikes (rows.left (column j).right) = market.strikes (rows.middle (column j).left)
  separate : ∀ j k, j ≠ k → Disjoint ({(column j).left, (column j).right} : Set I)
    {(column k).left, (column k).right}

namespace IndependentGrid

variable {I J K : Type*} {market : OneFixingMarket K} (G : IndependentGrid market I J)

def nodes (i : I) := market.strikes (G.rows.middle i)
def left (j : J) := G.nodes (G.column j).left
def right (j : J) := G.nodes (G.column j).right
def point (j : J) := (G.column j).point

theorem cell_mem (j : J) : (G.left j, G.right j) ∈ G.cells := by
  have hc := (G.contains_triples (G.column j).left).2
  rw [(G.neighbors j).1] at hc
  exact hc

theorem disjoint_interiors {j k : J} (h : j ≠ k) :
    Disjoint (Ioo (G.left j) (G.right j)) (Ioo (G.left k) (G.right k)) := by
  rcases G.disjoint_cells _ (G.cell_mem j) _ (G.cell_mem k) with he | hd
  · have hl := G.node_injective ((congrArg Prod.fst he).symm)
    have hm : (G.column j).left ∈ ({(G.column j).left, (G.column j).right} : Set I) := by simp
    exact (Set.disjoint_left.mp (G.separate j k h) hm (by simp [hl])).elim
  · exact hd.1

/-- Column with the left limit or the actual point value at the threshold. -/
def sideColumn (jb : J × Bool) : ButterflyColumn I :=
  { G.column jb.1 with side := if jb.2 then .point else .left }

/-- A fragment assigns zero reward at the grid knot and the corresponding
lateral or actual reward at the threshold. -/
def fragment : Option (J × Bool) → Option (ButterflyFragment (J × Bool))
  | none => none
  | some (j, false) => some ⟨G.left j, G.point j, none, some (j, false)⟩
  | some (j, true) => some ⟨G.point j, G.right j, some (j, true), none⟩

/-- Select the unique active cell, with the right piece at the threshold. -/
noncomputable def label (x : ℝ) : Option (J × Bool) := by
  classical
  exact if h : ∃ j, x ∈ Ioo (G.left j) (G.right j) then
    some (h.choose, decide (G.point h.choose ≤ x)) else none

private theorem label_of_mem {x : ℝ} {j : J} (h : x ∈ Ioo (G.left j) (G.right j)) :
    G.label x = some (j, decide (G.point j ≤ x)) := by
  classical
  unfold label
  have he : ∃ k, x ∈ Ioo (G.left k) (G.right k) := ⟨j, h⟩
  rw [dite_eq_left he]
  have hj : he.choose = j := by
    by_contra hn
    exact Set.disjoint_left.mp (G.disjoint_interiors hn) he.choose_spec h
  change some (he.choose, decide (G.point he.choose ≤ x)) = _
  rw [hj]

variable [Fintype J]

private theorem measurable_label [MeasurableSpace (Option (J × Bool))] : Measurable G.label := by
  apply measurable_to_countable'
  intro a
  rcases a with _ | ⟨j, b⟩
  · have he : G.label ⁻¹' ({none} : Set (Option (J × Bool))) =
        (⋃ k, Ioo (G.left k) (G.right k))ᶜ := by
      ext x
      classical
      simp [label]
    rw [he]
    exact (MeasurableSet.iUnion fun _ => measurableSet_Ioo).compl
  · have he : G.label ⁻¹' {some (j, b)} =
        Ioo (G.left j) (G.right j) ∩ (if b then Ici (G.point j) else Iio (G.point j)) := by
      ext x
      change G.label x = some (j, b) ↔ _
      classical
      constructor
      · intro hx
        have hj : x ∈ Ioo (G.left j) (G.right j) := by
          unfold label at hx
          split at hx
          · rename_i h
            have he : h.choose = j := (Prod.ext_iff.mp (Option.some.inj hx)).1
            simpa only [he] using h.choose_spec
          · simp at hx
        have hb := (Prod.ext_iff.mp (Option.some.inj ((G.label_of_mem hj).symm.trans hx))).2
        cases b <;> simp_all
      · rintro ⟨hj, hb⟩
        rw [G.label_of_mem hj]
        cases b <;> simp_all
    rw [he]
    exact measurableSet_Ioo.inter (by cases b <;> simp [measurableSet_Ici, measurableSet_Iio])

omit [Fintype J] in
private theorem node_outside (i : I) (j : J) : G.nodes i ∉ Ioo (G.left j) (G.right j) := by
  intro hx
  rcases G.strikes_outside _ (G.cell_mem j) (G.rows.middle i) with h | h
  · exact hx.1.not_ge h
  · exact hx.2.not_ge h

/-- The target differs from the quoted-strike spline by one elementary
threshold residual on each open active cell. -/
noncomputable def target [Fintype K] (g : StaticCertificate K) (kind : J → CellBreakpoint) (x : ℝ) : ℝ :=
  market.hedgeValue g x + ∑ j, (Ioo (G.left j) (G.right j)).indicator
    ((kind j).residual (G.left j) (G.point j) (G.right j)) x

private theorem target_outside [Fintype K] (g : StaticCertificate K) (kind : J → CellBreakpoint)
    {x : ℝ} (hx : ∀ j, x ∉ Ioo (G.left j) (G.right j)) : G.target g kind x = market.hedgeValue g x := by
  simp [target, indicator_of_notMem, hx]

private theorem target_inside [Fintype K] (g : StaticCertificate K) (kind : J → CellBreakpoint)
    {x : ℝ} {j : J} (hx : x ∈ Ioo (G.left j) (G.right j)) :
    G.target g kind x = market.hedgeValue g x + (kind j).residual (G.left j) (G.point j) (G.right j) x := by
  classical
  unfold target
  rw [Finset.sum_eq_single j]
  · rw [indicator_of_mem hx]
  · intro k _ hkj
    exact indicator_of_notMem (fun hk => Set.disjoint_left.mp (G.disjoint_interiors hkj) hk hx) _
  · simp

private theorem continuous_hedge [Fintype K] (g : StaticCertificate K) :
    Continuous (market.hedgeValue g) := by
  unfold hedgeValue staticHedge putPayoff
  fun_prop

private theorem measurable_breakpoint (kind : CellBreakpoint) (z : ℝ) : Measurable (kind.payoff z) := by
  cases kind
  · unfold CellBreakpoint.payoff
    exact measurable_const.ite measurableSet_Ici measurable_const
  · unfold CellBreakpoint.payoff putPayoff
    fun_prop

private theorem measurable_residual (kind : CellBreakpoint) (l z r : ℝ) : Measurable (kind.residual l z r) := by
  have hbase := measurable_breakpoint kind z
  have hu : Continuous (fun x => upperAtomMass l r 1 x) := by
    unfold upperAtomMass
    split_ifs <;> fun_prop
  have hl : Continuous (fun x => lowerAtomMass l r 1 x) := continuous_const.sub hu
  exact hbase.sub ((hl.measurable.mul measurable_const).add (hu.measurable.mul measurable_const))

omit [Fintype J] in
private theorem residual_bound (j : J) (kind : CellBreakpoint) {x : ℝ}
    (hx : x ∈ Ioo (G.left j) (G.right j)) :
    |kind.residual (G.left j) (G.point j) (G.right j) x| ≤
      |kind.reward (G.point j - G.left j) (G.right j - G.point j) false| +
      |kind.reward (G.point j - G.left j) (G.right j - G.point j) true| := by
  obtain ⟨hl, hr⟩ := G.interior j
  change G.left j < G.point j at hl
  change G.point j < G.right j at hr
  have hmul {p r : ℝ} (hp : 0 ≤ p) (h1 : p ≤ 1) : |p * r| ≤ |r| := by
    rw [abs_mul, abs_of_nonneg hp]
    simpa using mul_le_mul_of_nonneg_right h1 (abs_nonneg r)
  by_cases hh : x < G.point j
  · rw [kind.residual_left hl hr hh]
    apply le_add_of_le_of_nonneg _ (abs_nonneg _)
    have hp := upperAtomMass_nonneg hl.le (show G.left j * 1 ≤ x by simpa using hx.1.le)
    have h1 := lowerAtomMass_nonneg hl.le (zero_le_one : (0 : ℝ) ≤ 1)
      (show x ≤ G.point j * 1 by simpa using hh.le)
    exact hmul hp (sub_nonneg.mp h1)
  · have hh' := le_of_not_gt hh
    rw [kind.residual_right hl hr hh']
    apply le_add_of_nonneg_of_le (abs_nonneg _) _
    have hp := lowerAtomMass_nonneg hr.le (zero_le_one : (0 : ℝ) ≤ 1)
      (show x ≤ G.right j * 1 by simpa using hx.2.le)
    have h1 := upperAtomMass_nonneg hr.le (show G.point j * 1 ≤ x by simpa using hh')
    exact hmul hp (sub_le_self _ h1)

private theorem target_integrable [Fintype K] (g : StaticCertificate K) (kind : J → CellBreakpoint)
    (μ : market.Law) : Integrable (G.target g kind) (μ.val : Measure ℝ) := by
  apply Integrable.add
  · exact integrable_staticHedge μ.2.2.1 (fun k => integrable_putPayoff μ.2.2.1 (market.strikes k)) _ _ _
  · apply integrable_finsetSum
    intro j _
    have hm := (measurable_residual (kind j) (G.left j) (G.point j) (G.right j)).indicator
      (measurableSet_Ioo (a := G.left j) (b := G.right j))
    refine market.integrable_of_bounded μ hm (C :=
      |(kind j).reward (G.point j - G.left j) (G.right j - G.point j) false| +
      |(kind j).reward (G.point j - G.left j) (G.right j - G.point j) true|) ?_
    intro x _
    by_cases hx : x ∈ Ioo (G.left j) (G.right j)
    · simpa only [indicator_of_mem hx] using G.residual_bound j (kind j) hx
    · rw [indicator_of_notMem hx, abs_zero]
      positivity

omit [Fintype J] in
private theorem staticHedge_affine [Fintype K] (g : StaticCertificate K) (j : J) :
    ∃ a b : ℝ, ∀ x ∈ Icc (G.left j) (G.right j), market.hedgeValue g x = a + b * x := by
  let p (k : K) := if market.strikes k ≤ G.left j then 0 else market.strikes k
  let s (k : K) : ℝ := if market.strikes k ≤ G.left j then 0 else -1
  refine ⟨g.cash + ∑ k, g.position k * p k, g.slope + ∑ k, g.position k * s k, fun x hx => ?_⟩
  have he (k : K) : putPayoff (market.strikes k) x = p k + s k * x := by
    by_cases h : market.strikes k ≤ G.left j
    · simp [p, s, h, putPayoff, max_eq_right (sub_nonpos.mpr (h.trans hx.1))]
    · have h' := (G.strikes_outside _ (G.cell_mem j) k).resolve_left h
      have hxk : x ≤ market.strikes k := hx.2.trans h'
      rw [putPayoff, max_eq_left (sub_nonneg.mpr hxk)]
      simp [p, s, h, sub_eq_add_neg]
  simp only [hedgeValue, staticHedge, id_eq, he, mul_add, add_mul, Finset.sum_add_distrib,
    Finset.sum_mul, mul_assoc]
  ring

private theorem target_charge_chord [Fintype K] [Fintype I] [DecidableEq I]
    (g : StaticCertificate K) (kind : J → CellBreakpoint) (j : J) :
    ∑ i, (G.column j).charge G.nodes i * G.target g kind (G.nodes i) = market.hedgeValue g (G.point j) := by
  obtain ⟨δ, s, hs⟩ := G.staticHedge_affine g j
  obtain ⟨hl, hr⟩ := G.interior j
  change G.left j < G.point j at hl
  change G.point j < G.right j at hr
  rw [ButterflyColumn.charge_sum_mul]
  have hL : G.target g kind (G.left j) = δ + s * G.left j :=
    (G.target_outside g kind (G.node_outside (G.column j).left)).trans (hs _ ⟨le_rfl, (hl.trans hr).le⟩)
  have hR : G.target g kind (G.right j) = δ + s * G.right j :=
    (G.target_outside g kind (G.node_outside (G.column j).right)).trans (hs _ ⟨(hl.trans hr).le, le_rfl⟩)
  change lowerAtomMass (G.left j) (G.right j) 1 (G.point j) * G.target g kind (G.left j) +
    upperAtomMass (G.left j) (G.right j) 1 (G.point j) * G.target g kind (G.right j) = _
  rw [hL, hR, hs _ ⟨hl.le, hr.le⟩]
  have hm := atomMass_sum (G.left j) (G.right j) 1 (G.point j)
  have hp := atomMass_moment (show G.left j * 1 ≤ G.point j by simpa using hl.le)
    (show G.point j ≤ G.right j * 1 by simpa using hr.le)
  linear_combination δ * hm + s * hp

private noncomputable def targetSide [Fintype K] (g : StaticCertificate K) (kind : J → CellBreakpoint)
    (k : J × Bool) : ℝ := market.hedgeValue g (G.point k.1) +
  (kind k.1).reward (G.point k.1 - G.left k.1) (G.right k.1 - G.point k.1) k.2

private theorem target_side_reward [Fintype K] (g : StaticCertificate K) (kind : J → CellBreakpoint)
    (k : J × Bool) : (G.sideColumn k).RewardLimit (G.target g kind) (G.targetSide g kind k) := by
  rcases k with ⟨j, b⟩
  obtain ⟨hl, hr⟩ := G.interior j
  change G.left j < G.point j at hl
  change G.point j < G.right j at hr
  cases b
  · change Tendsto (G.target g kind) (𝓝[<] G.point j) (𝓝 (G.targetSide g kind (j, false)))
    let r := (kind j).reward (G.point j - G.left j) (G.right j - G.point j) false
    have hc : Continuous (fun x => market.hedgeValue g x + upperAtomMass (G.left j) (G.point j) 1 x * r) := by
      apply (continuous_hedge g).add
      apply Continuous.mul _ continuous_const
      unfold upperAtomMass
      simp only [hl.ne, ite_false]
      fun_prop
    have hcont := ((hc.continuousAt (x := G.point j)).tendsto).mono_left
      (nhdsWithin_le_nhds (s := Iio (G.point j)))
    have hu : upperAtomMass (G.left j) (G.point j) 1 (G.point j) = 1 := by
      simp [upperAtomMass, hl.ne, sub_ne_zero.mpr hl.ne']
    have he : G.target g kind =ᶠ[𝓝[<] G.point j]
        fun x => market.hedgeValue g x + upperAtomMass (G.left j) (G.point j) 1 x * r := by
      filter_upwards [Ioo_mem_nhdsLT hl] with x hx
      rw [G.target_inside g kind ⟨hx.1, hx.2.trans hr⟩, (kind j).residual_left hl hr hx.2]
    exact (by simpa only [targetSide, hu, one_mul, r] using hcont.congr' he.symm)
  · change G.target g kind (G.point j) = G.targetSide g kind (j, true)
    rw [G.target_inside g kind ⟨hl, hr⟩, (kind j).residual_right hl hr le_rfl]
    simp [targetSide, lowerAtomMass, upperAtomMass, hr.ne]

private theorem target_butterfly_reward [Fintype K] [Fintype I] [DecidableEq I]
    (g : StaticCertificate K) (kind : J → CellBreakpoint) (k : J × Bool) :
    butterflyReward G.nodes G.sideColumn (G.target g kind) (G.targetSide g kind) k =
      (kind k.1).reward (G.point k.1 - G.left k.1) (G.right k.1 - G.point k.1) k.2 := by
  unfold butterflyReward targetSide
  change market.hedgeValue g (G.point k.1) + _ -
    (∑ i, (G.column k.1).charge G.nodes i * G.target g kind (G.nodes i)) = _
  rw [G.target_charge_chord]
  ring

omit [Fintype J] in
private theorem hat_left (j : J) {x : ℝ} (hx : x ∈ Icc (G.left j) (G.right j)) :
    G.rows.hat market (G.column j).left x = (G.right j - x) / (G.right j - G.left j) := by
  obtain ⟨hl, hr⟩ := G.ordered_triples (G.column j).left
  have hw : G.left j < G.right j := (G.interior j).1.trans (G.interior j).2
  unfold QuotedButterflyRows.hat
  rw [putButterfly_eq_hat hl hr]
  change market.strikes (G.rows.left (G.column j).left) < G.left j at hl
  change (if x ≤ market.strikes (G.rows.left (G.column j).left) then 0 else
    if x ≤ G.left j then (x - market.strikes (G.rows.left (G.column j).left)) /
      (G.left j - market.strikes (G.rows.left (G.column j).left)) else
    if x ≤ market.strikes (G.rows.right (G.column j).left) then
      (market.strikes (G.rows.right (G.column j).left) - x) /
      (market.strikes (G.rows.right (G.column j).left) - G.left j) else 0) = _
  rw [show market.strikes (G.rows.right (G.column j).left) = G.right j from (G.neighbors j).1,
    ite_eq_right (not_le_of_gt (hl.trans_le hx.1)), ite_eq_left hx.2]
  by_cases hh : x ≤ G.left j
  · have he := le_antisymm hh hx.1
    simp [he, sub_ne_zero.mpr hl.ne', sub_ne_zero.mpr hw.ne']
  · simp [hh]

omit [Fintype J] in
private theorem hat_right (j : J) {x : ℝ} (hx : x ∈ Icc (G.left j) (G.right j)) :
    G.rows.hat market (G.column j).right x = (x - G.left j) / (G.right j - G.left j) := by
  obtain ⟨hl, hr⟩ := G.ordered_triples (G.column j).right
  unfold QuotedButterflyRows.hat
  rw [putButterfly_eq_hat hl hr]
  change (if x ≤ market.strikes (G.rows.left (G.column j).right) then 0 else
    if x ≤ G.right j then (x - market.strikes (G.rows.left (G.column j).right)) /
      (G.right j - market.strikes (G.rows.left (G.column j).right)) else _) = _
  rw [show market.strikes (G.rows.left (G.column j).right) = G.left j from (G.neighbors j).2,
    ite_eq_left hx.2]
  by_cases hh : x ≤ G.left j
  · have he := le_antisymm hh hx.1
    simp [he]
  · simp [hh]

omit [Fintype J] in
private theorem hat_affine {i : I} (j : J) (hi : i = (G.column j).left ∨ i = (G.column j).right) :
    ∃ a b : ℝ, ∀ x ∈ Icc (G.left j) (G.right j), G.rows.hat market i x = a + b * x := by
  let w := G.right j - G.left j
  rcases hi with rfl | rfl
  · refine ⟨G.right j / w, -(1 / w), fun x hx => ?_⟩
    rw [G.hat_left j hx]
    simp [w, div_eq_mul_inv]
    ring
  · refine ⟨-(G.left j / w), 1 / w, fun x hx => ?_⟩
    rw [G.hat_right j hx]
    simp [w, div_eq_mul_inv]
    ring

omit [Fintype J] in
private theorem hat_nonneg (i : I) (x : ℝ) : 0 ≤ G.rows.hat market i x :=
  putButterfly_nonneg (G.ordered_triples i).1 (G.ordered_triples i).2 x

omit [Fintype J] in
private theorem charge_le_hat [DecidableEq I] (j : J) (i : I) :
    (G.column j).charge G.nodes i ≤ G.rows.hat market i (G.point j) := by
  have hh : G.point j ∈ Icc (G.left j) (G.right j) := ⟨(G.interior j).1.le, (G.interior j).2.le⟩
  have he : G.point j - G.left j + (G.right j - G.point j) = G.right j - G.left j := by ring
  obtain ⟨hl, hr⟩ := (G.column j).charge_endpoints G.nodes (G.interior j)
  change (G.column j).charge G.nodes (G.column j).left =
    (G.right j - G.point j) / (G.point j - G.left j + (G.right j - G.point j)) at hl
  change (G.column j).charge G.nodes (G.column j).right =
    (G.point j - G.left j) / (G.point j - G.left j + (G.right j - G.point j)) at hr
  by_cases hi : i = (G.column j).left
  · rw [hi, hl, he, G.hat_left j hh]
  by_cases hi' : i = (G.column j).right
  · rw [hi', hr, he, G.hat_right j hh]
  simpa [ButterflyColumn.charge, hi, hi'] using G.hat_nonneg i (G.point j)

omit [Fintype J] in
private theorem left_fragment_budget [DecidableEq I] (j : J) {x : ℝ}
    (hx : x ∈ Icc (G.left j) (G.point j)) (i : I) :
    let p : ButterflyFragment (J × Bool) := ⟨G.left j, G.point j, none, some (j, false)⟩
    p.interpolate (fun k => (G.sideColumn k).charge G.nodes i) x ≤ G.rows.hat market i x := by
  dsimp only
  by_cases hi : i = (G.column j).left ∨ i = (G.column j).right
  · obtain ⟨a, b, ha⟩ := G.hat_affine j hi
    have hl : G.left j ≤ G.point j := (G.interior j).1.le
    have hr : G.point j ≤ G.right j := (G.interior j).2.le
    rw [ha x ⟨hx.1, hx.2.trans hr⟩]
    refine ButterflyFragment.interpolate_le_affine _ hx ?_ ?_
    · rw [← ha _ ⟨le_rfl, hl.trans hr⟩]
      exact G.hat_nonneg i _
    · change (G.column j).charge G.nodes i ≤ a + b * G.point j
      rw [← ha _ ⟨hl, hr⟩]
      exact G.charge_le_hat j i
  · obtain ⟨hl, hr⟩ := not_or.mp hi
    simpa [ButterflyFragment.interpolate, sideColumn, ButterflyColumn.charge, hl, hr] using G.hat_nonneg i x

omit [Fintype J] in
private theorem right_fragment_budget [DecidableEq I] (j : J) {x : ℝ}
    (hx : x ∈ Icc (G.point j) (G.right j)) (i : I) :
    let p : ButterflyFragment (J × Bool) := ⟨G.point j, G.right j, some (j, true), none⟩
    p.interpolate (fun k => (G.sideColumn k).charge G.nodes i) x ≤ G.rows.hat market i x := by
  dsimp only
  by_cases hi : i = (G.column j).left ∨ i = (G.column j).right
  · obtain ⟨a, b, ha⟩ := G.hat_affine j hi
    have hl : G.left j ≤ G.point j := (G.interior j).1.le
    have hr : G.point j ≤ G.right j := (G.interior j).2.le
    rw [ha x ⟨hl.trans hx.1, hx.2⟩]
    refine ButterflyFragment.interpolate_le_affine _ hx ?_ ?_
    · change (G.column j).charge G.nodes i ≤ a + b * G.point j
      rw [← ha _ ⟨hl, hr⟩]
      exact G.charge_le_hat j i
    · change 0 ≤ a + b * G.right j
      rw [← ha _ ⟨hl.trans hr, le_rfl⟩]
      exact G.hat_nonneg i _
  · obtain ⟨hl, hr⟩ := not_or.mp hi
    simpa [ButterflyFragment.interpolate, sideColumn, ButterflyColumn.charge, hl, hr] using G.hat_nonneg i x

private theorem fragment_valid [Fintype K] [Fintype I] [DecidableEq I]
    (g : StaticCertificate K) (kind : J → CellBreakpoint) (x : ℝ) :
    match G.fragment (G.label x) with
    | none => G.target g kind x - market.hedgeValue g x = 0 ∧ ∀ i, 0 ≤ G.rows.hat market i x
    | some p => x ∈ Icc p.lower p.upper ∧
        G.target g kind x - market.hedgeValue g x =
          p.interpolate (butterflyReward G.nodes G.sideColumn (G.target g kind) (G.targetSide g kind)) x ∧
        ∀ i, p.interpolate (fun j => (G.sideColumn j).charge G.nodes i) x ≤ G.rows.hat market i x := by
  classical
  by_cases he : ∃ j, x ∈ Ioo (G.left j) (G.right j)
  · obtain ⟨j, hx⟩ := he
    rw [G.label_of_mem hx]
    have hl : G.left j < G.point j := (G.interior j).1
    have hr : G.point j < G.right j := (G.interior j).2
    by_cases hz : G.point j ≤ x
    · simp only [hz, decide_true, fragment]
      have hp : x ∈ Icc (G.point j) (G.right j) := ⟨hz, hx.2.le⟩
      refine ⟨hp, ?_, G.right_fragment_budget j hp⟩
      rw [G.target_inside g kind hx, add_sub_cancel_left, (kind j).residual_right hl hr hz]
      simp [ButterflyFragment.interpolate, G.target_butterfly_reward]
    · simp only [hz, decide_false, fragment]
      have hp : x ∈ Icc (G.left j) (G.point j) := ⟨hx.1.le, (lt_of_not_ge hz).le⟩
      refine ⟨hp, ?_, G.left_fragment_budget j hp⟩
      rw [G.target_inside g kind hx, add_sub_cancel_left, (kind j).residual_left hl hr (lt_of_not_ge hz)]
      simp [ButterflyFragment.interpolate, G.target_butterfly_reward]
  · have hh (j : J) : x ∉ Ioo (G.left j) (G.right j) := fun h => he ⟨j, h⟩
    have hnone : G.label x = none := by unfold label; rw [dite_eq_right he]
    rw [hnone]
    exact ⟨sub_eq_zero.mpr (G.target_outside g kind hh), fun i => G.hat_nonneg i x⟩

/-- Weights of the atom payoff that represents the fixed-price diameter. -/
noncomputable def weights (kind : J → CellBreakpoint) (j : J) : ℝ :=
  (kind j).weight (G.point j - G.left j) (G.right j - G.point j)

/-- The diameter at exact vanilla prices is the sum of the four-strike
contributions. The affine fragments and one-sided rewards are derived
from the two actual payoffs. -/
theorem exact_price_diameter [Fintype K] [Fintype I] [DecidableEq I]
    (μ : market.Law) (price : K → ℝ)
    (hexact : ∀ k, market.quotes k = ⟨some (price k), some (price k)⟩)
    (g : StaticCertificate K) (kind : J → CellBreakpoint) :
    let prices := range fun ν : market.Law => market.price ν (G.target g kind)
    sSup prices - sInf prices = ∑ j, G.weights kind j * individualMass G.nodes (G.rows.capacity market price) (G.column j) := by
  classical
  let _ : MeasurableSpace (Option (J × Bool)) := ⊤
  let _ : MeasurableSingletonClass (Option (J × Bool)) := ⟨fun _ => trivial⟩
  have hnodes : G.nodes = fun i => market.strikes (G.rows.middle i) := rfl
  have he := market.exact_grid_butterfly_extrema μ G.rows price hexact G.node_injective G.node_nonnegative
    G.ordered_triples G.cells G.cells_ordered G.cells_nonnegative G.strikes_outside G.disjoint_cells
    G.contains_triples G.sideColumn (fun k => G.interior k.1) (fun k => G.cell_mem k.1)
    g (G.target g kind) (G.target_integrable g kind)
    (fun x hx => G.target_outside g kind (fun j => hx _ (G.cell_mem j)))
    (G.targetSide g kind) (G.target_side_reward g kind) G.label G.measurable_label G.fragment
    (fun x _ => by
      have hf := G.fragment_valid g kind x
      rw [hnodes] at hf
      cases hh : G.fragment (G.label x) <;> simpa only [hh] using hf)
  dsimp only at he ⊢
  rw [he.1, he.2, add_sub_sub_cancel]
  have hnon (i : I) : 0 ≤ G.rows.capacity market price i := by
    rw [← market.integral_hat_eq_capacity μ G.rows price hexact i]
    exact integral_nonneg (G.hat_nonneg i)
  have hreward : butterflyReward (fun i => market.strikes (G.rows.middle i)) G.sideColumn
      (G.target g kind) (G.targetSide g kind) =
      fun k => (kind k.1).reward (G.point k.1 - G.left k.1) (G.right k.1 - G.point k.1) k.2 :=
    funext (G.target_butterfly_reward g kind)
  rw [hreward]
  have hm : (∑ j, G.weights kind j * individualMass G.nodes (G.rows.capacity market price) (G.column j)) =
      ∑ j, individualMass G.nodes (G.rows.capacity market price) (G.column j) * G.weights kind j :=
    Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [hm]
  exact independent_threshold_spread G.nodes G.column G.interior
    (G.rows.capacity market price) hnon G.separate kind

/-- The active geometry is unaffected by exact disclosure of the put prices. -/
noncomputable def afterReveal (μ : market.Law) : IndependentGrid (market.revealPuts μ) I J where
  rows := G.rows
  cells := G.cells
  column := G.column
  node_injective := G.node_injective
  node_nonnegative := G.node_nonnegative
  ordered_triples := G.ordered_triples
  cells_ordered := G.cells_ordered
  cells_nonnegative := G.cells_nonnegative
  strikes_outside := G.strikes_outside
  disjoint_cells := G.disjoint_cells
  contains_triples := G.contains_triples
  interior := G.interior
  neighbors := G.neighbors
  separate := G.separate

/-- Corollary 54.2, equation (16). With admissible initial put bands, the
worst diameter after exact disclosure is the supremum of the weighted
threshold atom payoff over the original market. -/
theorem worst_revealed_diameter [Fintype K] [Fintype I] [DecidableEq I]
    (μ₀ : market.Law) (g : StaticCertificate K) (kind : J → CellBreakpoint) :
    let diameter (μ : market.Law) :=
      let M := market.revealPuts μ
      let prices := range fun ν : M.Law => M.price ν (G.target g kind)
      sSup prices - sInf prices
    sSup (range diameter) = sSup (range fun μ : market.Law => market.price μ (atomicPayoff G.point (G.weights kind))) := by
  let _ : Nonempty market.Law := ⟨μ₀⟩
  have hw (j : J) : 0 ≤ G.weights kind j :=
    (kind j).weight_nonnegative _ _ (sub_pos.mpr (G.interior j).1) (sub_pos.mpr (G.interior j).2)
  apply market.worst_exact_reveal_eq_atomic_supremum _ _ _ hw
  intro μ
  let M := market.revealPuts μ
  let E := G.afterReveal μ
  let price (k : K) := market.putPrice μ (market.strikes k)
  have he (k : K) : M.quotes k = ⟨some (price k), some (price k)⟩ := rfl
  have hd := E.exact_price_diameter (market.law_after_reveal μ) price he g kind
  have hmax := M.exact_grid_maximum_atom_payoff (market.law_after_reveal μ) E.rows price he
    E.node_injective E.node_nonnegative E.ordered_triples E.cells E.cells_ordered E.cells_nonnegative
    E.strikes_outside E.disjoint_cells E.contains_triples E.column E.interior E.neighbors E.separate
    (G.weights kind) hw
  change IsGreatest (range fun ν : M.Law => M.price ν (atomicPayoff G.point (G.weights kind)))
    (sSup (range fun ν : M.Law => M.price ν (E.target g kind)) -
      sInf (range fun ν : M.Law => M.price ν (E.target g kind)))
  rw [hd]
  exact hmax

end IndependentGrid

end DufetelleMath.MathematicalFinance.OneFixingMarket
