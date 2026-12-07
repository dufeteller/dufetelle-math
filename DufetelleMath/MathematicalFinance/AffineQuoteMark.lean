import DufetelleMath.MathematicalFinance.OneFixingHedge

/-! Minimax affine marks from two oppositely signed quote hedges. -/

open Set MeasureTheory
open scoped BigOperators

namespace DufetelleMath.MathematicalFinance.OneFixingMarket

open DufetelleMath.Optimization

variable {K S : Type*} [Fintype K] [Fintype S] (market : OneFixingMarket K)

/-- The signed portfolio costs determine the intercept. The disclosed put
positions multiply the midpoints of the actual replies. -/
noncomputable def affineMark (upper lower : StaticCertificate K) (position : S → ℝ)
    (reply : MarketInformation.Reply S) : ℝ :=
  (market.hedgeCost upper - market.hedgeCost lower) / 2 + dot position (fun j => ((reply j).1 + (reply j).2) / 2)

/-- The affine mark has half the pre-response hedge width as uniform error. -/
theorem affineMark_uniformError (H : ℝ → ℝ) (strike width position : S → ℝ)
    (upper lower : StaticCertificate K) (hiH : ∀ μ : market.Law, Integrable H (μ.val : Measure ℝ))
    (hcapUpper : ∀ k, (market.quotes k).support (upper.position k) = some (upper.caps k))
    (hcapLower : ∀ k, (market.quotes k).support (lower.position k) = some (lower.caps k))
    (hdomUpper : ∀ x, 0 ≤ x → H x ≤ market.hedgeValue upper x + ∑ j, position j * putPayoff (strike j) x)
    (hdomLower : ∀ x, 0 ≤ x → -H x ≤ market.hedgeValue lower x + ∑ j, (-position j) * putPayoff (strike j) x) :
    MarketInformation.UniformError Set.univ width (market.newPutValues strike) (fun μ => market.price μ H)
      (market.affineMark upper lower position)
      ((market.hedgeCost upper + market.hedgeCost lower + ∑ j, |position j| * width j) / 2) := by
  intro reply p hcompat
  let center (j : S) := ((reply j).1 + (reply j).2) / 2
  let signal := market.newPutValues strike p
  have hw (j : S) : |signal j - center j| ≤ width j / 2 := by
    obtain ⟨hb, hl, hr⟩ := hcompat j (mem_univ _)
    change (reply j).2 - (reply j).1 ≤ width j at hb
    change (reply j).1 ≤ signal j at hl
    change signal j ≤ (reply j).2 at hr
    dsimp [center]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have he : |dot position signal - dot position center| ≤ (∑ j, |position j| * width j) / 2 := by
    simp only [dot, ← Finset.sum_sub_distrib, ← mul_sub, Finset.sum_div]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => by
      rw [abs_mul, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (hw j) (abs_nonneg _))
  have hu := market.signed_put_bound p (hiH p) strike position upper 1 hcapUpper
    (fun x hx => by simpa using hdomUpper x hx)
  have hl := market.signed_put_bound p (hiH p) strike (fun j => -position j) lower (-1) hcapLower
    (fun x hx => by simpa using hdomLower x hx)
  have hneg : dot (fun j => -position j) signal = -(dot position signal) := by
    simp [dot, Finset.sum_neg_distrib]
  simp only [one_mul] at hu
  simp only [neg_one_mul] at hl
  change -market.price p H ≤ market.hedgeCost lower + dot (fun j => -position j) signal at hl
  rw [hneg] at hl
  change market.price p H ≤ market.hedgeCost upper + dot position signal at hu
  change |market.price p H - ((market.hedgeCost upper - market.hedgeCost lower) / 2 + dot position center)| ≤ _
  obtain ⟨hleft, hright⟩ := abs_le.mp he
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end DufetelleMath.MathematicalFinance.OneFixingMarket
