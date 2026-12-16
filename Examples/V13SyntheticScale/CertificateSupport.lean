import Examples.V13SyntheticScale.Physical

/-! Components used by the exact large-benchmark certificate checks. -/

open MeasureTheory DufetelleMath.MathematicalFinance DufetelleMath.Probability

set_option autoImplicit false

namespace DufetelleMath.Examples.V13SyntheticScale

/-- Assemble the executable path and quote checks from component
proofs, so larger cases can check each node and quote separately. -/
theorem benchmark_verify_of_checks
    {I P : Type*} [Fintype I] [DecidableEq I] [Fintype P]
    {r : ℕ} (tree : RationalPathTree I P)
    (hLaw : IsRationalLaw tree.mass)
    (hRow : ∀ i : I, (∑ p, if tree.node p = i then
      tree.mass p*(tree.terminal p-tree.initial i) else 0) = 0)
    (hPos : ∀ p, 0 ≤ tree.initial (tree.node p) ∧ 0 ≤ tree.terminal p)
    (hMean : tree.price (fun x _ => x) = 1)
    (hBand : ∀ k, ((normalizedMarket r).quote k).Contains
      (tree.price ((normalizedMarket r).payoff k))) :
    tree.verifyNormalizedMarket (normalizedMarket r) = true := by
  exact Bool.and_eq_true_iff.mpr
    ⟨Bool.and_eq_true_iff.mpr ⟨(verifyRationalLaw_eq_true _).mpr hLaw,decide_eq_true hRow⟩,
      decide_eq_true ⟨hPos,hMean,hBand⟩⟩

/-- Each quoted put and its full bid–ask band survives under dyadic refinement. -/
theorem exists_refinedQuote (r : ℕ) (k : QuoteIndex r) :
    ∃ k' : QuoteIndex (r+1),
      normalizedBand k' = normalizedBand k ∧
      ∀ x y, quotedValue k' x y = quotedValue k x y := by
  obtain ⟨j,hj⟩ := strike_mono_refinement r k.2
  let k' : QuoteIndex (r+1) := (k.1,j)
  have hn : normalizedStrike (r+1) j = normalizedStrike r k.2 := by
    unfold normalizedStrike
    rw [hj]
  have hM : midpoint k' = midpoint k := by
    unfold midpoint
    change tree.price (putPayoff k.1 (strike (r+1) j)) =
      tree.price (putPayoff k.1 (strike r k.2))
    rw [hj]
  refine ⟨k',?_,fun x y => ?_⟩
  · rw [normalizedBand_from_reference,normalizedBand_from_reference,hM]
  · unfold quotedValue
    change DufetelleMath.MathematicalFinance.putPayoff (normalizedStrike (r+1) j : ℝ)
        (if k.1 = 0 then x else y) =
      DufetelleMath.MathematicalFinance.putPayoff (normalizedStrike r k.2 : ℝ)
        (if k.1 = 0 then x else y)
    rw [hn]

/-- A refined market law restricts to any coarser grid without
changing its probability law or either fixing random variable. -/
noncomputable def MarketLaw.restrictRefinement
    {r : ℕ} {Ω : Type*} [MeasurableSpace Ω] (L : MarketLaw (r+1) Ω) : MarketLaw r Ω :=
  { L with
    quotes := fun k => by
      obtain ⟨k',hb,hp⟩ := exists_refinedQuote r k
      rw [← hb]
      simpa only [hp] using L.quotes k' }

/-- Common-marginal witness pairs on a refined grid are still
physical witness pairs on the coarser grid, at the same price gap. -/
theorem exists_coarse_pair_of_refinement
    {r : ℕ} {Ω : Type*} [MeasurableSpace Ω] (L R : MarketLaw (r+1) Ω) (h : L.SameMarginals R) :
    ∃ A B : MarketLaw r Ω, A.SameMarginals B ∧
      A.autocallPrice-B.autocallPrice = L.autocallPrice-R.autocallPrice :=
  ⟨L.restrictRefinement,R.restrictRefinement,h,rfl⟩

end DufetelleMath.Examples.V13SyntheticScale
