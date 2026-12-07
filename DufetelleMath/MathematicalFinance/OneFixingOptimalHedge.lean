import Foundations.Optimization.RealPolyhedronDual
import DufetelleMath.MathematicalFinance.AffineQuoteMark
import DufetelleMath.MathematicalFinance.OneFixingClosedExtrema
import DufetelleMath.MathematicalFinance.OneFixingHedge

/-! Real finite linear program for the optimal signed hedge at one fixing. -/

open MeasureTheory Set
open scoped BigOperators

namespace DufetelleMath.MathematicalFinance.OneFixingClosedProgram

open DufetelleMath.MeasureTheory DufetelleMath.Optimization DufetelleMath.Probability OneFixingOuterColumns
open OneFixingMarket

variable {I K S : Type*} [Fintype I] [Fintype K] [Fintype S]
  (D : OneFixingClosedProgram I K S)

local notation "Columns" => I ⊕ (I × Bool)
local notation "Variables" => Bool × Columns
local notation "Rows" => (Bool × Columns) ⊕ ((Bool × Bool) ⊕
  ((Bool × Bool) ⊕ ((Bool × K × Bool) ⊕ (S × Bool))))

private def sign (b : Bool) : ℝ := if b then 1 else -1

private def coordinate (b : Bool) (x : Variables → ℝ) (i : Columns) : ℝ := x (b, i)

private def copy (b : Bool) (v : Columns → ℝ) (x : Variables) : ℝ :=
  if b = x.1 then v x.2 else 0

private theorem dot_copy (b : Bool) (v : Columns → ℝ) (x : Variables → ℝ) :
    dot (copy b v) x = dot v (coordinate b x) := by
  cases b <;> simp [dot, copy, coordinate, Fintype.sum_prod_type]

private noncomputable def massCoeff : Columns → ℝ
  | .inl _ => 1
  | .inr (i, b) => (D.partition.cell i).columnMass b

private noncomputable def firstMomentCoeff : Columns → ℝ :=
  (underlyingPieces D.partition).columnValue D.partition

omit [Fintype K] [Fintype S] in
private theorem dot_massCoeff (v : Columns → ℝ) :
    dot (massCoeff D) v = ∑ c, probabilityMass D.partition v c := by
  apply Finset.sum_congr rfl
  rintro (i | ⟨i, b⟩) _ <;> simp [massCoeff, probabilityMass]

private noncomputable def pairCoeff (v : Columns → ℝ) (x : Variables) : ℝ := -(sign x.1) * v x.2

private theorem dot_pairCoeff (v : Columns → ℝ) (x : Variables → ℝ) :
    dot (pairCoeff v) x = dot v (coordinate false x) - dot v (coordinate true x) := by
  simp [dot, coordinate, pairCoeff, Fintype.sum_prod_type, sign,
    neg_mul, Finset.sum_neg_distrib, sub_eq_add_neg]

private noncomputable def hedgeMatrix [DecidableEq I] : Rows → Variables → ℝ
  | .inl (b, c) => copy b (fun d => if c = d then -1 else 0)
  | .inr (.inl (b, s)) => copy b (fun c => sign s * massCoeff D c)
  | .inr (.inr (.inl (b, s))) => copy b (fun c => sign s * firstMomentCoeff D c)
  | .inr (.inr (.inr (.inl (b, k, s)))) => copy b (fun c => sign s * (D.put k).pieces.columnValue D.partition c)
  | .inr (.inr (.inr (.inr (j, s)))) => fun c =>
      sign s * pairCoeff ((D.signal j).pieces.columnValue D.partition) c

private noncomputable def hedgeRhs : Rows → ℝ
  | .inl _ => 0
  | .inr (.inl (_, s)) => sign s
  | .inr (.inr (.inl (_, s))) => sign s * D.market.forward
  | .inr (.inr (.inr (.inl (_, k, s)))) => if s then D.upper k else -D.lower k
  | .inr (.inr (.inr (.inr (j, _)))) => D.width j

private noncomputable def hedgeObjective : Variables → ℝ := pairCoeff (D.target.pieces.columnValue D.partition)

variable [DecidableEq I]

omit [Fintype K] [Fintype S] in
private theorem apply_hedgeMatrix (x : Variables → ℝ) (r : Rows) :
    multiply (hedgeMatrix D) x r =
      match r with
      | .inl (b, c) => -x (b, c)
      | .inr (.inl (b, s)) => sign s * ∑ c, probabilityMass D.partition (coordinate b x) c
      | .inr (.inr (.inl (b, s))) => sign s * dot (firstMomentCoeff D) (coordinate b x)
      | .inr (.inr (.inr (.inl (b, k, s)))) => sign s * D.closedPrice (D.put k) (coordinate b x)
      | .inr (.inr (.inr (.inr (j, s)))) => sign s *
          (D.closedPrice (D.signal j) (coordinate false x) - D.closedPrice (D.signal j) (coordinate true x)) := by
  have hscale (s : Bool) (v : Columns → ℝ) (b : Bool) :
      dot (copy b (fun c => sign s * v c)) x = sign s * dot v (coordinate b x) := by
    rw [dot_copy]
    simp only [dot, mul_assoc, ← Finset.mul_sum]
  rcases r with ⟨b, c⟩ | (⟨b, s⟩ | (⟨b, s⟩ | (⟨b, k, s⟩ | ⟨j, s⟩)))
  · change dot (copy b (fun d => if c = d then -1 else 0)) x = -x (b, c)
    rw [dot_copy]
    simp [dot, coordinate, ite_mul]
  · change dot (copy b (fun c => sign s * massCoeff D c)) x = _
    rw [hscale, dot_massCoeff]
  · exact hscale s (firstMomentCoeff D) b
  · exact hscale s ((D.put k).pieces.columnValue D.partition) b
  · change dot (fun c => sign s * pairCoeff ((D.signal j).pieces.columnValue D.partition) c) x = _
    rw [show dot (fun c => sign s * pairCoeff ((D.signal j).pieces.columnValue D.partition) c) x =
        sign s * dot (pairCoeff ((D.signal j).pieces.columnValue D.partition)) x from by
      simp [dot, mul_assoc, Finset.mul_sum]]
    rw [dot_pairCoeff]
    rfl

omit [Fintype K] [Fintype S] in
private theorem constraints_iff (x : Variables → ℝ) :
    (∀ i, multiply (hedgeMatrix D) x i ≤ hedgeRhs D i) ↔
      D.ClosedPair (coordinate false x) (coordinate true x) := by
  constructor
  · intro h
    have hn (b : Bool) (c : Columns) : 0 ≤ x (b, c) := by
      simpa [apply_hedgeMatrix, hedgeRhs] using h (.inl (b, c))
    have hp (b : Bool) : D.Feasible (coordinate b x) := by
      refine ⟨hn b, ⟨?_, ?_⟩, ?_, ?_⟩
      · rintro (i | ⟨i, s⟩)
        · exact hn b _
        · have hs : 0 ≤ (D.partition.cell i).columnMass s := by
            unfold HalfOpenCell.columnMass
            split <;> norm_num
          exact mul_nonneg hs (hn b _)
      · apply le_antisymm
        · simpa [apply_hedgeMatrix, hedgeRhs, sign] using h (.inr (.inl (b, true)))
        · simpa [apply_hedgeMatrix, hedgeRhs, sign] using h (.inr (.inl (b, false)))
      · apply le_antisymm
        · simpa [apply_hedgeMatrix, hedgeRhs, sign, firstMomentCoeff] using h (.inr (.inr (.inl (b, true))))
        · simpa [apply_hedgeMatrix, hedgeRhs, sign, firstMomentCoeff] using h (.inr (.inr (.inl (b, false))))
      · intro k
        constructor
        · simpa [apply_hedgeMatrix, hedgeRhs, sign] using h (.inr (.inr (.inr (.inl (b, k, false)))))
        · simpa [apply_hedgeMatrix, hedgeRhs, sign] using h (.inr (.inr (.inr (.inl (b, k, true)))))
    refine ⟨hp false, hp true, fun j => abs_le.mpr ⟨?_, ?_⟩⟩
    · have hneg := h (.inr (.inr (.inr (.inr (j, false)))))
      simp only [apply_hedgeMatrix, hedgeRhs, sign, Bool.false_eq_true, ite_false, neg_one_mul] at hneg
      linarith
    · simpa [apply_hedgeMatrix, hedgeRhs, sign] using h (.inr (.inr (.inr (.inr (j, true)))))
  · intro h i
    have hp (b : Bool) : D.Feasible (coordinate b x) := by
      cases b
      · exact h.1
      · exact h.2.1
    rcases i with ⟨b, c⟩ | (⟨b, s⟩ | (⟨b, s⟩ | (⟨b, k, s⟩ | ⟨j, s⟩)))
    · simpa [apply_hedgeMatrix, hedgeRhs, coordinate] using (hp b).1 c
    · simpa only [apply_hedgeMatrix, hedgeRhs, (hp b).2.1.2, mul_one] using le_rfl (a := sign s)
    · simpa only [apply_hedgeMatrix, hedgeRhs, firstMomentCoeff, (hp b).2.2.1] using
        le_rfl (a := sign s * D.market.forward)
    · cases s
      · simpa [apply_hedgeMatrix, hedgeRhs, sign] using ((hp b).2.2.2 k).1
      · simpa [apply_hedgeMatrix, hedgeRhs, sign] using ((hp b).2.2.2 k).2
    · obtain ⟨hl, hu⟩ := abs_le.mp (h.2.2 j)
      cases s
      · simp [apply_hedgeMatrix, hedgeRhs, sign]
        linarith
      · simpa [apply_hedgeMatrix, hedgeRhs, sign] using hu

private theorem exists_dual (anchor : D.Anchor) :
    ∃ (y : Rows → ℝ), (∀ r, 0 ≤ y r) ∧ transposeMultiply (hedgeMatrix D) y = hedgeObjective D ∧
      IsLUB {p : ℝ | ∃ hi lo : D.market.Law, D.PhysicalPair hi lo ∧
        D.market.price hi D.target.payoff - D.market.price lo D.target.payoff = p} (dot y (hedgeRhs D)) := by
  obtain ⟨w, v, hpair, hmax, hlub⟩ := D.exists_closed_max_isLUB_physical anchor
  let x (p : Variables) : ℝ := if p.1 then v p.2 else w p.2
  have hw : coordinate false x = w := by ext c; rfl
  have hv : coordinate true x = v := by ext c; rfl
  have hx : ∀ i, multiply (hedgeMatrix D) x i ≤ hedgeRhs D i := by
    rw [constraints_iff, hw, hv]
    exact hpair
  have hm : IsMaxOn (dot (hedgeObjective D)) {z | ∀ i, dot (hedgeMatrix D i) z ≤ hedgeRhs D i} x := by
    intro z hz
    have hz' := (constraints_iff D z).mp hz
    simpa [hedgeObjective, dot_pairCoeff, closedPrice, hw, hv] using hmax _ _ hz'
  obtain ⟨y, hy, he, hcost⟩ := exists_real_optimal_dual (hedgeMatrix D) (hedgeRhs D) (hedgeObjective D) hx hm
  refine ⟨y, hy, he, ?_⟩
  rwa [hcost, hedgeObjective, dot_pairCoeff, hw, hv]

private def nonnegWeight (y : Rows → ℝ) (b : Bool) (c : Columns) : ℝ := y (.inl (b, c))
private def cashWeight (y : Rows → ℝ) (b s : Bool) : ℝ := y (.inr (.inl (b, s)))
private def forwardWeight (y : Rows → ℝ) (b s : Bool) : ℝ := y (.inr (.inr (.inl (b, s))))
private def oldWeight (y : Rows → ℝ) (b : Bool) (k : K) (s : Bool) : ℝ := y (.inr (.inr (.inr (.inl (b, k, s)))))
private def signalWeight (y : Rows → ℝ) (j : S) (s : Bool) : ℝ := y (.inr (.inr (.inr (.inr (j, s)))))

private def balance (w : Bool → ℝ) : ℝ := w true - w false

private theorem sum_balance (w : Bool → ℝ) (a : ℝ) :
    ∑ s, w s * (sign s * a) = balance w * a := by
  simp [balance, sign]
  ring

omit [DecidableEq I] in
private theorem sum_rows (g : Rows → ℝ) :
    (∑ r, g r) = (∑ b, ∑ c, nonnegWeight g b c) + (∑ b, ∑ s, cashWeight g b s) +
      (∑ b, ∑ s, forwardWeight g b s) + (∑ b, ∑ k, ∑ s, oldWeight g b k s) +
      (∑ j, ∑ s, signalWeight g j s) := by
  simp only [nonnegWeight, cashWeight, forwardWeight, oldWeight, signalWeight, Fintype.sum_sum_type,
    Fintype.sum_prod_type, add_assoc]

private noncomputable def portfolio (y : Rows → ℝ) (b : Bool) : OneFixingMarket.StaticCertificate K where
  cash := balance (cashWeight y b)
  slope := balance (forwardWeight y b)
  position k := balance (oldWeight y b k)
  caps k := max (balance (oldWeight y b k) * D.lower k) (balance (oldWeight y b k) * D.upper k)

omit [Fintype I] [Fintype K] [Fintype S] [DecidableEq I] in
private theorem portfolio_caps (anchor : D.Anchor) (y : Rows → ℝ) (b : Bool) (k : K) :
    (D.market.quotes k).support ((portfolio D y b).position k) = some ((portfolio D y b).caps k) := by
  let pos := balance (oldWeight y b k)
  change (D.market.quotes k).support pos = some (max (pos * D.lower k) (pos * D.upper k))
  have ho : D.lower k ≤ D.upper k := ((anchor.bands_strict k).1.trans (anchor.bands_strict k).2).le
  rw [D.bands k]
  by_cases hz : pos = 0
  · simp [Interval.support, hz]
  by_cases hp : 0 < pos
  · simp [Interval.support, hz, hp, max_eq_right (mul_le_mul_of_nonneg_left ho hp.le)]
  · simp [Interval.support, hz, hp, max_eq_left (mul_le_mul_of_nonpos_left ho (le_of_not_gt hp))]

private theorem priced_dot_dual (y : Rows → ℝ) (x : Variables → ℝ) :
    dot y (multiply (hedgeMatrix D) x) =
      (∑ b, ∑ c, nonnegWeight y b c * (-x (b, c))) +
      (∑ b, (portfolio D y b).cash * ∑ c, probabilityMass D.partition (coordinate b x) c) +
      (∑ b, (portfolio D y b).slope * dot (firstMomentCoeff D) (coordinate b x)) +
      (∑ b, ∑ k, (portfolio D y b).position k * D.closedPrice (D.put k) (coordinate b x)) +
      ∑ j, balance (signalWeight y j) *
        (D.closedPrice (D.signal j) (coordinate false x) - D.closedPrice (D.signal j) (coordinate true x)) := by
  change (∑ r, y r * multiply (hedgeMatrix D) x r) = _
  rw [sum_rows]
  simp only [nonnegWeight, cashWeight, forwardWeight, oldWeight, signalWeight, portfolio, apply_hedgeMatrix,
    ← sum_balance]

omit [DecidableEq I] in
private theorem cost_of_dual (y : Rows → ℝ) (hy : ∀ r, 0 ≤ y r) (anchor : D.Anchor) :
    D.market.hedgeCost (portfolio D y false) + D.market.hedgeCost (portfolio D y true) +
      (∑ j, |balance (signalWeight y j)| * D.width j) ≤ dot y (hedgeRhs D) := by
  have hband (b : Bool) (k : K) : (portfolio D y b).caps k ≤
      ∑ s, oldWeight y b k s * (if s then D.upper k else -D.lower k) := by
    have ho : D.lower k ≤ D.upper k := ((anchor.bands_strict k).1.trans (anchor.bands_strict k).2).le
    have hl : 0 ≤ oldWeight y b k false := hy _
    have hu : 0 ≤ oldWeight y b k true := hy _
    simp only [portfolio, balance, Fintype.sum_bool, Bool.false_eq_true, ite_false, ite_true, max_le_iff]
    constructor
    · nlinarith [mul_nonneg hu (sub_nonneg.mpr ho)]
    · nlinarith [mul_nonneg hl (sub_nonneg.mpr ho)]
  have hsignal (j : S) : |balance (signalWeight y j)| * D.width j ≤ ∑ s, signalWeight y j s * D.width j := by
    have h₀ : 0 ≤ signalWeight y j false := hy _
    have h₁ : 0 ≤ signalWeight y j true := hy _
    rw [Fintype.sum_bool, ← add_mul]
    apply mul_le_mul_of_nonneg_right _ (D.width_pos j).le
    exact abs_le.mpr ⟨by dsimp [balance]; linarith, by dsimp [balance]; linarith⟩
  have hbands (b : Bool) := Finset.sum_le_sum (s := Finset.univ) (fun k _ => hband b k)
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hsignal j)
  unfold dot
  rw [sum_rows]
  simp only [nonnegWeight, cashWeight, forwardWeight, oldWeight, signalWeight, hedgeRhs, mul_zero,
    Finset.sum_const_zero, zero_add, Fintype.sum_bool, OneFixingMarket.hedgeCost, portfolio] at *
  simp only [sign, Bool.false_eq_true, ite_false, ite_true, neg_one_mul, one_mul, mul_one, mul_neg,
    balance, cashWeight, forwardWeight, oldWeight, signalWeight, sub_eq_add_neg] at *
  linarith [hbands false, hbands true, hs]

omit [Fintype K] [Fintype S] [DecidableEq I] in
private theorem input_at_point {x : ℝ} (hx : 0 ≤ x) :
    let v := weights D.partition (Measure.dirac x)
    (∀ c, 0 ≤ v c) ∧ (∑ c, probabilityMass D.partition v c) = 1 ∧
      dot (firstMomentCoeff D) v = x ∧ ∀ p : ClosurePayoff D.partition, D.closedPrice p v = p.payoff x := by
  let μ := Measure.dirac x
  have hn : ∀ᵐ z ∂μ, 0 ≤ z := (ae_dirac_iff (measurableSet_Ici : MeasurableSet (Ici (0 : ℝ)))).mpr hx
  have hi : Integrable (id : ℝ → ℝ) μ := integrable_dirac (by simp)
  refine ⟨weights_nonnegative D.partition μ hi, ?_, ?_, fun p => ?_⟩
  · let unit : OneFixingAffinePieces I := ⟨fun _ => 1, fun _ => ⟨0, 1⟩⟩
    have he (c : Columns) : unit.columnValue D.partition c = massCoeff D c := by
      rcases c with i | ⟨i, b⟩ <;> simp [unit, massCoeff, OneFixingAffinePieces.columnValue]
    have h := integral_eq_dot_weights D.partition μ hn hi (fun _ => 1) (integrable_const _) unit
      ⟨fun _ => rfl, fun _ _ _ => by simp [unit, AffineLine.eval]⟩
    rw [show (∫ _ : ℝ, (1 : ℝ) ∂μ) = 1 from integral_dirac _ _, show unit.columnValue D.partition = massCoeff D from funext he,
      dot_massCoeff] at h
    exact h.symm
  · have h := integral_eq_dot_weights D.partition μ hn hi id hi (underlyingPieces D.partition)
      ⟨fun _ => rfl, fun _ _ _ => by simp [underlyingPieces, AffineLine.eval]⟩
    rw [show (∫ z, id z ∂μ) = x from integral_dirac _ _] at h
    exact h.symm
  · have h := integral_eq_dot_weights D.partition μ hn hi p.payoff (integrable_dirac (by simp)) p.pieces p.compatible
    rw [show (∫ z, p.payoff z ∂μ) = p.payoff x from integral_dirac _ _] at h
    exact h.symm

private theorem payoff_le_of_dual (y : Rows → ℝ) (hy : ∀ r, 0 ≤ y r)
    (he : transposeMultiply (hedgeMatrix D) y = hedgeObjective D) (b : Bool) {x : ℝ} (hx : 0 ≤ x) :
    -(sign b) * D.target.payoff x ≤ D.market.hedgeValue (portfolio D y b) x +
      ∑ j, (-(sign b) * balance (signalWeight y j)) * (D.signal j).payoff x := by
  let v := weights D.partition (Measure.dirac x)
  let z (p : Variables) : ℝ := if p.1 = b then v p.2 else 0
  obtain ⟨hv, hmass, hmean, hprice⟩ := D.input_at_point hx
  change (∑ c, probabilityMass D.partition v c) = 1 at hmass
  change dot (firstMomentCoeff D) v = x at hmean
  change ∀ p : ClosurePayoff D.partition, D.closedPrice p v = p.payoff x at hprice
  have hz : ∀ p, 0 ≤ z p := by
    intro p
    by_cases h : p.1 = b <;> simp [z, h, v, hv]
  have hn : (∑ side, ∑ c, nonnegWeight y side c * (-z (side, c))) ≤ 0 := by
    apply Finset.sum_nonpos
    intro side _
    exact Finset.sum_nonpos fun c _ => mul_nonpos_of_nonneg_of_nonpos (hy _) (neg_nonpos.mpr (hz _))
  have hvzero (f : Columns → ℝ) : dot f (fun _ => 0) = 0 := by simp [dot]
  have hmasszero : (∑ c, probabilityMass D.partition (fun _ => 0) c) = 0 := by
    rw [← dot_massCoeff, hvzero]
  have hpricezero (p : ClosurePayoff D.partition) : D.closedPrice p (fun _ => 0) = 0 := hvzero _
  have hcoord (k : Bool) : coordinate k z = if k = b then v else fun _ => 0 := by
    ext c
    by_cases h : k = b <;> simp [coordinate, z, h]
  have hvalue : dot (hedgeObjective D) z = dot y (multiply (hedgeMatrix D) z) := by
    rw [← he, dot_transposeMultiply]
  rw [priced_dot_dual, hedgeObjective, dot_pairCoeff] at hvalue
  change D.closedPrice D.target (coordinate false z) - D.closedPrice D.target (coordinate true z) = _ at hvalue
  simp only [hcoord] at hvalue
  cases b <;> simp only [Bool.false_eq_true, Bool.true_eq_false, ite_true, ite_false, Fintype.sum_bool,
    hmass, hmean, hprice, hmasszero, hvzero, hpricezero, mul_zero, mul_one, sub_zero, zero_sub, add_zero,
    zero_add, Finset.sum_const_zero, sign, neg_neg, one_mul, neg_mul, mul_neg,
    hedgeValue, staticHedge, id_eq, D.put_eq] at hvalue hn ⊢
  all_goals linarith

omit [DecidableEq I] in
/-- The minimum signed hedge cost in (14) is attained and is equal to the
worst physical diameter under the strict anchor of Lemma 53.2 and positive widths. -/
theorem exists_optimal_signed_hedge (anchor : D.Anchor) (strike : S → ℝ)
    (hs : ∀ j, (D.signal j).payoff = putPayoff (strike j)) :
    ∃ (upper lower : OneFixingMarket.StaticCertificate K) (position : S → ℝ),
      (∀ k, (D.market.quotes k).support (upper.position k) = some (upper.caps k)) ∧
      (∀ k, (D.market.quotes k).support (lower.position k) = some (lower.caps k)) ∧
      (∀ x, 0 ≤ x → D.target.payoff x ≤ D.market.hedgeValue upper x + ∑ j, position j * putPayoff (strike j) x) ∧
      (∀ x, 0 ≤ x → -D.target.payoff x ≤ D.market.hedgeValue lower x + ∑ j, (-position j) * putPayoff (strike j) x) ∧
      D.market.hedgeCost upper + D.market.hedgeCost lower + (∑ j, |position j| * D.width j) =
        MarketInformation.worstDiameter Set.univ D.width (D.market.newPutValues strike)
          (fun μ => D.market.price μ D.target.payoff) := by
  classical
  let _ : Nonempty D.market.Law := ⟨anchor.law⟩
  obtain ⟨y, hy, he, hlub⟩ := D.exists_dual anchor
  let upper := portfolio D y false
  let lower := portfolio D y true
  let position (j : S) := balance (signalWeight y j)
  have hcU := D.portfolio_caps anchor y false
  have hcL := D.portfolio_caps anchor y true
  have hdomU (x : ℝ) (hx : 0 ≤ x) : D.target.payoff x ≤
      D.market.hedgeValue upper x + ∑ j, position j * putPayoff (strike j) x := by
    simpa [position, upper, sign, hs] using D.payoff_le_of_dual y hy he false hx
  have hdomL (x : ℝ) (hx : 0 ≤ x) : -D.target.payoff x ≤
      D.market.hedgeValue lower x + ∑ j, (-position j) * putPayoff (strike j) x := by
    simpa [position, lower, sign, hs] using D.payoff_le_of_dual y hy he true hx
  refine ⟨upper, lower, position, hcU, hcL, hdomU, hdomL, ?_⟩
  have hpair (p q : D.market.Law) : D.PhysicalPair p q ↔
      ∀ j ∈ (Set.univ : Set S), |D.market.newPutValues strike p j - D.market.newPutValues strike q j| ≤ D.width j := by
    simp [PhysicalPair, hs, OneFixingMarket.newPutValues, OneFixingMarket.putPrice]
  have hlub' : IsLUB (MarketInformation.pairDifferences Set.univ D.width (D.market.newPutValues strike)
      (fun μ => D.market.price μ D.target.payoff)) (dot y (hedgeRhs D)) := by
    simpa only [MarketInformation.pairDifferences, hpair] using hlub
  have hw : MarketInformation.worstDiameter Set.univ D.width (D.market.newPutValues strike)
      (fun μ => D.market.price μ D.target.payoff) = dot y (hedgeRhs D)  := hlub'.csSup_eq ⟨0, anchor.law, anchor.law,
        fun j _ => by simpa using (D.width_pos j).le, sub_self _⟩
  apply le_antisymm
  · rw [hw]
    exact D.cost_of_dual y hy anchor
  · exact D.market.worstDiameter_le_hedge D.target.payoff strike D.width position upper lower
      (fun j => (D.width_pos j).le) (D.target.integrable D.market) hcU hcL hdomU hdomL

omit [DecidableEq I] in
/-- A signed optimal hedge produces the affine mark with the minimax radius. -/
theorem exists_affine_mark_at_minimax_risk (anchor : D.Anchor) (strike : S → ℝ)
    (hs : ∀ j, (D.signal j).payoff = putPayoff (strike j)) :
    ∃ (upper lower : OneFixingMarket.StaticCertificate K) (position : S → ℝ),
      MarketInformation.UniformError Set.univ D.width (D.market.newPutValues strike)
        (fun μ => D.market.price μ D.target.payoff) (D.market.affineMark upper lower position)
        (MarketInformation.worstDiameter Set.univ D.width (D.market.newPutValues strike)
          (fun μ => D.market.price μ D.target.payoff) / 2) := by
  obtain ⟨upper, lower, position, hcU, hcL, hdU, hdL, hcost⟩ := D.exists_optimal_signed_hedge anchor strike hs
  refine ⟨upper, lower, position, ?_⟩
  rw [← hcost]
  exact D.market.affineMark_uniformError D.target.payoff strike D.width position upper lower
    (D.target.integrable D.market) hcU hcL hdU hdL

end DufetelleMath.MathematicalFinance.OneFixingClosedProgram
