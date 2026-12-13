import DufetelleMath.MathematicalFinance.FragmentedButterflyGrid
import DufetelleMath.MathematicalFinance.PutSplineReplication

/-! Physical butterfly price extrema using the spline specified as a payoff. -/

open MeasureTheory Set
open scoped Topology

namespace DufetelleMath.MathematicalFinance.OneFixingMarket.FragmentedButterflyGrid

open DufetelleMath.Optimization

/-- The butterfly price formulas for the payoff of the reference spline.
The hedge positions in cash, underlying and quoted puts are derived from
its piecewise affine structure. -/
theorem exact_price_extrema_of_putSpline {K I C : Type*} {market : OneFixingMarket K}
    (G : FragmentedButterflyGrid market I C) [Fintype K] [Fintype I] [DecidableEq I] [Fintype C]
    (μ₀ : market.Law) (putPrice : K → ℝ)
    (hexact : ∀ k, market.quotes k = ⟨some (putPrice k), some (putPrice k)⟩)
    (hinj : Function.Injective market.strikes) (S H : ℝ → ℝ)
    (hS : AffineBetweenPutKnots (Finset.univ.image market.strikes) S)
    (hH : ∀ μ : market.Law, Integrable H (μ.val : Measure ℝ))
    (hOutside : ∀ x, (∀ c, x ∉ Ioo (G.left c) (G.right c)) → H x = S x)
    (hCont : ∀ i, ContinuousAt H (G.nodes i))
    (atSide : G.Column → ℝ) (hSide : ∀ j, (G.column j).RewardLimit H (atSide j))
    (hPiece : ∀ c, ∀ l ∈ insert (G.left c) (G.active c).knots,
      ∀ r ∈ insert (G.right c) (G.active c).knots, l < r →
        (∀ z ∈ (G.active c).knots, z ≤ l ∨ r ≤ z) →
        ∃ a b, ∀ y ∈ Ioo l r, H y - S y = a + b*y) :
    let A (i : I) (j : G.Column) := (G.column j).charge G.nodes i
    let q := G.rows.capacity market putPrice
    let e := butterflyReward G.nodes G.column H atSide
    let prices := range fun μ : market.Law => market.price μ H
    sInf prices = market.price μ₀ S - ButterflyBudget.value A q (fun j => -e j) ∧
      sSup prices = market.price μ₀ S + ButterflyBudget.value A q e := by
  obtain ⟨g,hg⟩ := market.exists_staticCertificate_of_putSpline hinj S hS
  have hvalue : market.splineValue g putPrice = market.price μ₀ S := by
    rw [← hg]
    have hquotes (i : K) : market.putPrice μ₀ (market.strikes i) = putPrice i := by
      have hi := μ₀.2.2.2.2 i
      rw [hexact] at hi
      exact le_antisymm hi.2 hi.1
    have hi (i : K) : Integrable (putPayoff (market.strikes i)) (μ₀.val : Measure ℝ) :=
      integrable_putPayoff μ₀.2.2.1 _
    unfold splineValue OneFixingMarket.price hedgeValue
    rw [integral_staticHedge μ₀.2.2.1 hi,
      show (∫ x, id x ∂(μ₀.val : Measure ℝ)) = market.forward from μ₀.2.2.2.1]
    have h (i : K) : ∫ x, putPayoff (market.strikes i) x ∂(μ₀.val : Measure ℝ) = putPrice i :=
      hquotes i
    simp only [dot,h]
  have h := G.exact_price_extrema μ₀ putPrice hexact g H hH
    (by rw [hg]; exact hOutside) hCont atSide hSide (by rw [hg]; exact hPiece)
  simpa only [hvalue] using h

end DufetelleMath.MathematicalFinance.OneFixingMarket.FragmentedButterflyGrid
