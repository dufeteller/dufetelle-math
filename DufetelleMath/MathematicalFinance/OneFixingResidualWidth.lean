import DufetelleMath.MathematicalFinance.OneFixingOptimalHedge

/-! Equivalent residual-payoff formulation of the optimal quote hedge. -/

open Set MeasureTheory
open scoped BigOperators

namespace DufetelleMath.MathematicalFinance.OneFixingClosedProgram

open DufetelleMath.Optimization

variable {I K S : Type*} [Fintype I] [Fintype K] [Fintype S]
  (D : OneFixingClosedProgram I K S)

/-- The expected discounted payout after subtracting the disclosed puts. -/
noncomputable def residualPrice (strike position : S → ℝ) (p : D.market.Law) : ℝ :=
  D.market.price p D.target.payoff - dot position (D.market.newPutValues strike p)

omit [Fintype I] [Fintype K] in
/-- Expected residual price agrees with integrating the residual payoff. -/
theorem residualPrice_eq_integral (strike position : S → ℝ) (p : D.market.Law) :
    D.residualPrice strike position p =
      ∫ x, (D.target.payoff x - ∑ j, position j * putPayoff (strike j) x) ∂(p.val : Measure ℝ) := by
  have hi (j : S) : Integrable (fun x => position j * putPayoff (strike j) x) (p.val : Measure ℝ) :=
    (integrable_putPayoff p.2.2.1 _).const_mul _
  rw [integral_sub (D.target.integrable D.market p) (integrable_finsetSum _ fun j _ => hi j),
    integral_finsetSum _ fun j _ => hi j]
  simp [residualPrice, OneFixingMarket.newPutValues, OneFixingMarket.putPrice, OneFixingMarket.price,
    dot, integral_const_mul]

omit [Fintype I] [Fintype K] in
private theorem bounded_residual (strike position : S → ℝ) :
    BddAbove (range (D.residualPrice strike position)) ∧ BddBelow (range (D.residualPrice strike position)) := by
  obtain ⟨C, hC⟩ := D.target.bounded
  let B := C + ∑ j, |position j| * max (strike j) 0
  have hb (p : D.market.Law) : |D.residualPrice strike position p| ≤ B := by
    rw [D.residualPrice_eq_integral]
    let μ := (p.val : Measure ℝ)
    let f (x : ℝ) := D.target.payoff x - ∑ j, position j * putPayoff (strike j) x
    have hi (j : S) : Integrable (fun x => position j * putPayoff (strike j) x) μ :=
      (integrable_putPayoff p.2.2.1 _).const_mul _
    have hf : Integrable f μ := (D.target.integrable D.market p).sub (integrable_finsetSum _ fun j _ => hi j)
    have hpoint (x : ℝ) (hx : 0 ≤ x) : |f x| ≤ B :=
      (abs_sub _ _).trans (add_le_add (hC x hx) ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun j _ => by
          rw [abs_mul, abs_of_nonneg (show 0 ≤ putPayoff (strike j) x from le_max_right _ _)]
          exact mul_le_mul_of_nonneg_left (max_le_max_right _ (sub_le_self _ hx)) (abs_nonneg _))))
    have hμ : ∫ _ : ℝ, B ∂μ = B := by
      simp only [integral_const, probReal_univ, one_smul, μ]
    exact (abs_integral_le_integral_abs (f := f)).trans
      ((integral_mono_ae hf.abs (integrable_const B) (p.2.1.mono hpoint)).trans_eq hμ)
  exact ⟨⟨B, by rintro _ ⟨p, rfl⟩; exact (abs_le.mp (hb p)).2⟩,
    ⟨-B, by rintro _ ⟨p, rfl⟩; exact (abs_le.mp (hb p)).1⟩⟩

/-- Oscillation of the residual value, plus the quoted cost of uncertainty. -/
noncomputable def residualWidth (strike position : S → ℝ) : ℝ :=
  sSup (range (D.residualPrice strike position)) - sInf (range (D.residualPrice strike position)) +
    ∑ j, |position j| * D.width j

omit [Fintype I] [Fintype K] in
private theorem diameter_le_residualWidth (anchor : D.Anchor) (strike position : S → ℝ) :
    MarketInformation.worstDiameter Set.univ D.width (D.market.newPutValues strike)
      (fun p => D.market.price p D.target.payoff) ≤ D.residualWidth strike position := by
  obtain ⟨hAbove, hBelow⟩ := D.bounded_residual strike position
  unfold MarketInformation.worstDiameter
  apply csSup_le
  · exact ⟨0, anchor.law, anchor.law, fun j _ => by simpa using (D.width_pos j).le, sub_self _⟩
  · rintro _ ⟨p, q, hgap, rfl⟩
    have hp := le_csSup hAbove (mem_range_self p)
    have hq := csInf_le hBelow (mem_range_self q)
    have hcost : dot position (D.market.newPutValues strike p) - dot position (D.market.newPutValues strike q) ≤
        ∑ j, |position j| * D.width j := by
      simp only [dot, ← Finset.sum_sub_distrib, ← mul_sub]
      apply Finset.sum_le_sum
      intro j _
      exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hgap j (mem_univ _)) (abs_nonneg _))
    change D.market.price p D.target.payoff - dot position (D.market.newPutValues strike p) ≤
      sSup (range (D.residualPrice strike position)) at hp
    change sInf (range (D.residualPrice strike position)) ≤
      D.market.price q D.target.payoff - dot position (D.market.newPutValues strike q) at hq
    unfold residualWidth
    linarith

/-- The equivalent minimum over disclosed positions in V13, §53.3.
The residual-price oscillation is taken over the same market of true laws. -/
theorem residualWidth_minimum (anchor : D.Anchor) (strike : S → ℝ)
    (hs : ∀ j, (D.signal j).payoff = putPayoff (strike j)) :
    IsLeast (range (D.residualWidth strike))
      (MarketInformation.worstDiameter Set.univ D.width (D.market.newPutValues strike)
        (fun p => D.market.price p D.target.payoff)) := by
  obtain ⟨upper, lower, position, hcU, hcL, hdU, hdL, hcost⟩ := D.exists_optimal_signed_hedge anchor strike hs
  refine ⟨⟨position, ?_⟩, ?_⟩
  · have hupper : sSup (range (D.residualPrice strike position)) ≤ D.market.hedgeCost upper := by
      apply csSup_le ⟨_, mem_range_self anchor.law⟩
      rintro _ ⟨p, rfl⟩
      have h := D.market.signed_put_bound p (D.target.integrable D.market p) strike position upper 1 hcU
        (fun x hx => by simpa using hdU x hx)
      simp only [one_mul] at h
      unfold residualPrice
      linarith
    have hlower : -D.market.hedgeCost lower ≤ sInf (range (D.residualPrice strike position)) := by
      apply le_csInf ⟨_, mem_range_self anchor.law⟩
      rintro _ ⟨p, rfl⟩
      have h := D.market.signed_put_bound p (D.target.integrable D.market p) strike (fun j => -position j) lower (-1) hcL
        (fun x hx => by simpa using hdL x hx)
      simp only [neg_one_mul] at h
      have he : dot (fun j => -position j) (D.market.newPutValues strike p) =
          -(dot position (D.market.newPutValues strike p)) := by simp [dot, Finset.sum_neg_distrib]
      rw [he] at h
      unfold residualPrice
      linarith
    apply le_antisymm _ (D.diameter_le_residualWidth anchor strike position)
    rw [← hcost]
    unfold residualWidth
    linarith
  · rintro _ ⟨other, rfl⟩
    exact D.diameter_le_residualWidth anchor strike other

end DufetelleMath.MathematicalFinance.OneFixingClosedProgram
