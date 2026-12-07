import DufetelleMath.MathematicalFinance.ButterflyExactAtomPayoff
import DufetelleMath.MathematicalFinance.ButterflyIndependentValue

/-! Diameter after exact disclosure of all vanilla prices. -/

open MeasureTheory Set
open scoped BigOperators

namespace DufetelleMath.MathematicalFinance.OneFixingMarket

variable {K : Type*} (market : OneFixingMarket K)

/-- The market obtained by revealing the exact put prices of an admissible law. -/
noncomputable def revealPuts (μ : market.Law) : OneFixingMarket K where
  forward := market.forward
  strikes := market.strikes
  quotes k := ⟨some (market.putPrice μ (market.strikes k)), some (market.putPrice μ (market.strikes k))⟩

/-- The revealed market is exactly the old fibre at the disclosed prices. -/
theorem revealPuts_admissible_iff (μ : market.Law) (ν : MeasureTheory.ProbabilityMeasure ℝ) :
    (market.revealPuts μ).Admissible ν ↔
      ∃ h : market.Admissible ν, ∀ k, market.putPrice ⟨ν, h⟩ (market.strikes k) =
        market.putPrice μ (market.strikes k) := by
  constructor
  · intro hn
    have he (k : K) : (∫ x, putPayoff (market.strikes k) x ∂(ν : MeasureTheory.Measure ℝ)) =
        market.putPrice μ (market.strikes k) := le_antisymm (hn.2.2.2 k).2 (hn.2.2.2 k).1
    have ho : market.Admissible ν := ⟨hn.1, hn.2.1, hn.2.2.1, fun k => by
      rw [he k]
      exact μ.2.2.2.2 k⟩
    exact ⟨ho, he⟩
  · rintro ⟨hn, he⟩
    refine ⟨hn.1, hn.2.1, hn.2.2.1, fun k => ⟨(he k).ge, (he k).le⟩⟩

/-- Every originally admissible law belongs to the fibre of its own put quotes. -/
def law_after_reveal (μ : market.Law) : (market.revealPuts μ).Law :=
  ⟨μ.val, (market.revealPuts_admissible_iff μ μ.val).mpr ⟨μ.2, fun _ => rfl⟩⟩

/-- If each feasible exact-price diameter is the maximum of the same atom
contract on that fibre, maximizing over disclosures is the same as maximizing
that contract over the entire old market. This is the last step of (16). -/
theorem worst_exact_reveal_eq_atomic_supremum {J : Type*} [Fintype J] [Nonempty market.Law]
    (H : ℝ → ℝ) (point weight : J → ℝ) (hweight : ∀ j, 0 ≤ weight j)
    (hmatch : ∀ μ : market.Law,
      let M := market.revealPuts μ
      let prices := range fun ν : M.Law => M.price ν H
      IsGreatest (range fun ν : M.Law => M.price ν (atomicPayoff point weight))
        (sSup prices - sInf prices)) :
    (sSup (range fun μ : market.Law =>
      let M := market.revealPuts μ
      let prices := range fun ν : M.Law => M.price ν H
      sSup prices - sInf prices)) =
        sSup (range fun μ : market.Law => market.price μ (atomicPayoff point weight)) := by
  let width (μ : market.Law) : ℝ :=
    let M := market.revealPuts μ
    let prices := range fun ν : M.Law => M.price ν H
    sSup prices - sInf prices
  let atom (μ : market.Law) := market.price μ (atomicPayoff point weight)
  have hbox : BddAbove (range atom) := by
    refine ⟨∑ j, weight j, ?_⟩
    rintro _ ⟨μ, rfl⟩
    unfold atom OneFixingMarket.price
    rw [integral_atomicPayoff]
    apply Finset.sum_le_sum
    intro j _
    have hb : (μ.val : MeasureTheory.Measure ℝ).real {point j} ≤ 1 :=
      (MeasureTheory.measureReal_mono (subset_univ _)).trans_eq (MeasureTheory.probReal_univ)
    simpa using mul_le_mul_of_nonneg_left hb (hweight j)
  have hsub : range width ⊆ range atom := by
    rintro _ ⟨μ, rfl⟩
    obtain ⟨ν, hν⟩ := (hmatch μ).1
    obtain ⟨hn, _⟩ := (market.revealPuts_admissible_iff μ ν.val).mp ν.2
    exact ⟨⟨ν.val, hn⟩, hν⟩
  have hd : BddAbove (range width) := hbox.mono hsub
  change sSup (range width) = sSup (range atom)
  apply le_antisymm (csSup_le_csSup hbox (range_nonempty _) hsub)
  apply csSup_le (range_nonempty _)
  rintro _ ⟨μ, rfl⟩
  have hm : atom μ ≤ width μ := (hmatch μ).2 ⟨market.law_after_reveal μ, rfl⟩
  exact hm.trans (le_csSup hd (mem_range_self μ))

end DufetelleMath.MathematicalFinance.OneFixingMarket
