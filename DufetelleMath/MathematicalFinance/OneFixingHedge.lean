/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.OneFixingMarket

/-!
# One-fixing put hedges and the value of a quote box

A pair of pointwise static inequalities gives the before-response and
after-response bounds in V13, equations (14) and (15).
-/

open MeasureTheory Set
open scoped BigOperators

namespace DufetelleMath.MathematicalFinance.OneFixingMarket

open DufetelleMath.Optimization

variable {I J : Type*} [Fintype I] [Fintype J] (market : OneFixingMarket I)

/-- A static portfolio and the signed quote cost submitted for each old put. -/
structure StaticCertificate (I : Type*) where
  cash : ℝ
  slope : ℝ
  position : I → ℝ
  caps : I → ℝ

/-- Cash and forward cost plus the cost of the old put strip. -/
def hedgeCost (g : StaticCertificate I) : ℝ :=
  g.cash + g.slope * market.forward + ∑ i, g.caps i

/-- Pointwise payoff of the static positions at settlement. -/
def hedgeValue (g : StaticCertificate I) (x : ℝ) : ℝ :=
  staticHedge g.cash g.slope g.position id (fun i => putPayoff (market.strikes i)) x

/-- Value of the proposed additional puts in a given model. -/
noncomputable def newPutValues (k : J → ℝ) (μ : market.Law) (j : J) : ℝ :=
  market.putPrice μ (k j)

/-- Integrate a pointwise hedge and use the correct side of each old bid–ask quote. -/
theorem signed_put_bound (μ : market.Law) {H : ℝ → ℝ}
    (hiH : Integrable H (μ.val : Measure ℝ))
    (k : J → ℝ) (newPosition : J → ℝ) (g : StaticCertificate I) (sign : ℝ)
    (hcap : ∀ i, (market.quotes i).support (g.position i) = some (g.caps i))
    (hdom : ∀ x, 0 ≤ x → sign * H x ≤
      market.hedgeValue g x + ∑ j, newPosition j * putPayoff (k j) x) :
    sign * market.price μ H ≤ market.hedgeCost g + dot newPosition (market.newPutValues k μ) := by
  let S := market.hedgeValue g
  let P (j : J) (x : ℝ) := newPosition j * putPayoff (k j) x
  have hi (i : I) : Integrable (putPayoff (market.strikes i)) (μ.val : Measure ℝ) :=
    integrable_putPayoff μ.2.2.1 _
  have hS : Integrable S (μ.val : Measure ℝ) :=
    integrable_staticHedge μ.2.2.1 hi g.cash g.slope g.position
  have hP (j : J) : Integrable (P j) (μ.val : Measure ℝ) :=
    (integrable_putPayoff μ.2.2.1 _).const_mul _
  calc
    sign * market.price μ H = ∫ x, sign * H x ∂(μ.val : Measure ℝ) := (integral_const_mul _ _).symm
    _ ≤ ∫ x, S x + ∑ j, P j x ∂(μ.val : Measure ℝ) :=
      integral_mono_ae (hiH.const_mul _) (hS.add (integrable_finsetSum _ fun j _ => hP j))
        (μ.2.1.mono fun x hx => hdom x hx)
    _ = (∫ x, S x ∂(μ.val : Measure ℝ)) + dot newPosition (market.newPutValues k μ) := by
      have hadd := integral_add hS (integrable_finsetSum Finset.univ fun j _ => hP j)
      have hsum := integral_finsetSum Finset.univ fun j _ => hP j
      simpa [dot, newPutValues, putPrice, price, P, integral_const_mul] using hadd.trans
        (congrArg (fun z => (∫ x, S x ∂(μ.val : Measure ℝ)) + z) hsum)
    _ ≤ _ := add_le_add_left
      (integral_staticHedge_le μ.2.2.1 μ.2.2.2.1 hi g.cash g.slope g.position _
        μ.2.2.2.2 hcap) _

private theorem dot_sub_le_weighted_width (newPosition a b width : J → ℝ)
    (hgap : ∀ j, |a j - b j| ≤ width j) :
    dot newPosition a - dot newPosition b ≤ ∑ j, |newPosition j| * width j := by
  simp only [dot, ← Finset.sum_sub_distrib, ← mul_sub]
  exact Finset.sum_le_sum fun j _ => (le_abs_self _).trans
    (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hgap j) (abs_nonneg _))

/-- The two pointwise hedges bound the worst diameter before the reply, as in equation (14). -/
theorem worstDiameter_le_hedge [Nonempty market.Law] (H : ℝ → ℝ) (k width newPosition : J → ℝ)
    (gUpper gLower : StaticCertificate I) (hwidth : ∀ j, 0 ≤ width j)
    (hiH : ∀ μ : market.Law, Integrable H (μ.val : Measure ℝ))
    (hcapUpper : ∀ i, (market.quotes i).support (gUpper.position i) = some (gUpper.caps i))
    (hcapLower : ∀ i, (market.quotes i).support (gLower.position i) = some (gLower.caps i))
    (hdomUpper : ∀ x, 0 ≤ x → H x ≤
      market.hedgeValue gUpper x + ∑ j, newPosition j * putPayoff (k j) x)
    (hdomLower : ∀ x, 0 ≤ x → -H x ≤
      market.hedgeValue gLower x + ∑ j, (-newPosition j) * putPayoff (k j) x) :
    MarketInformation.worstDiameter Set.univ width (market.newPutValues k)
      (fun μ => market.price μ H) ≤
      market.hedgeCost gUpper + market.hedgeCost gLower + ∑ j, |newPosition j| * width j := by
  change sSup (MarketInformation.pairDifferences Set.univ width (market.newPutValues k)
    (fun μ => market.price μ H)) ≤ _
  apply csSup_le
  · obtain ⟨μ⟩ := ‹Nonempty market.Law›
    exact ⟨0, μ, μ, fun j _ => by simpa using hwidth j, sub_self _⟩
  · rintro _ ⟨μ, ν, hgap, rfl⟩
    have hu := market.signed_put_bound μ (hiH μ) k newPosition gUpper 1 hcapUpper
      (fun x hx => by simpa using hdomUpper x hx)
    have hl := market.signed_put_bound ν (hiH ν) k (fun j => -newPosition j) gLower (-1) hcapLower
      (fun x hx => by simpa using hdomLower x hx)
    have hneg : dot (fun j => -newPosition j) (market.newPutValues k ν) =
        -(dot newPosition (market.newPutValues k ν)) := by simp [dot, Finset.sum_neg_distrib]
    rw [one_mul] at hu
    rw [neg_one_mul, hneg] at hl
    have hs := dot_sub_le_weighted_width newPosition (market.newPutValues k μ)
      (market.newPutValues k ν) width (fun j => hgap j (mem_univ _))
    linarith

/-- The exact extremal linear costs of the observed quote box. -/
theorem dot_bounds_on_quote_box (newPosition terms bid ask : J → ℝ) (hbox : ∀ j, terms j ∈ Icc (bid j) (ask j)) :
    (∑ j, min (newPosition j * bid j) (newPosition j * ask j)) ≤ dot newPosition terms ∧
      dot newPosition terms ≤ ∑ j, max (newPosition j * bid j) (newPosition j * ask j) := by
  constructor
  · apply Finset.sum_le_sum
    intro j _
    by_cases h : 0 ≤ newPosition j
    · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left (hbox j).1 h)
    · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_left (hbox j).2 (le_of_not_ge h))
  · apply Finset.sum_le_sum
    intro j _
    by_cases h : 0 ≤ newPosition j
    · exact (mul_le_mul_of_nonneg_left (hbox j).2 h).trans (le_max_right _ _)
    · exact (mul_le_mul_of_nonpos_left (hbox j).1 (le_of_not_ge h)).trans (le_max_left _ _)

/-- The extremal costs are attained at sign-selected corners of every nonempty box. -/
theorem quoteBox_cost_attained (position bid ask : J → ℝ) (horder : ∀ j, bid j ≤ ask j) :
    ∃ low high : J → ℝ,
      (∀ j, low j ∈ Icc (bid j) (ask j) ∧ high j ∈ Icc (bid j) (ask j)) ∧
      dot position low = (∑ j, min (position j * bid j) (position j * ask j)) ∧
      dot position high = (∑ j, max (position j * bid j) (position j * ask j)) := by
  let low (j : J) := if 0 ≤ position j then bid j else ask j
  let high (j : J) := if 0 ≤ position j then ask j else bid j
  refine ⟨low, high, ?_, ?_, ?_⟩
  · intro j
    by_cases h : 0 ≤ position j <;> simp [low, high, h, horder j]
  · apply Finset.sum_congr rfl
    intro j _
    by_cases h : 0 ≤ position j
    · simp [low, h, min_eq_left (mul_le_mul_of_nonneg_left (horder j) h)]
    · simp [low, h, min_eq_right (mul_le_mul_of_nonpos_left (horder j) (le_of_not_ge h))]
  · apply Finset.sum_congr rfl
    intro j _
    by_cases h : 0 ≤ position j
    · simp [high, h, max_eq_right (mul_le_mul_of_nonneg_left (horder j) h)]
    · simp [high, h, max_eq_left (mul_le_mul_of_nonpos_left (horder j) (le_of_not_ge h))]

/-- The online two-sided hedge bound of equation (15).
The realized box may have any widths. -/
theorem price_mem_hedge_box (μ : market.Law) (H : ℝ → ℝ) (k newPosition bid ask : J → ℝ)
    (gUpper gLower : StaticCertificate I) (hiH : Integrable H (μ.val : Measure ℝ))
    (hcapUpper : ∀ i, (market.quotes i).support (gUpper.position i) = some (gUpper.caps i))
    (hcapLower : ∀ i, (market.quotes i).support (gLower.position i) = some (gLower.caps i))
    (hdomUpper : ∀ x, 0 ≤ x → H x ≤
      market.hedgeValue gUpper x + ∑ j, newPosition j * putPayoff (k j) x)
    (hdomLower : ∀ x, 0 ≤ x → -H x ≤
      market.hedgeValue gLower x + ∑ j, (-newPosition j) * putPayoff (k j) x)
    (hbox : ∀ j, market.newPutValues k μ j ∈ Icc (bid j) (ask j)) :
    market.price μ H ∈ Icc
      (-market.hedgeCost gLower + ∑ j, min (newPosition j * bid j) (newPosition j * ask j))
      (market.hedgeCost gUpper + ∑ j, max (newPosition j * bid j) (newPosition j * ask j)) := by
  have hu := market.signed_put_bound μ hiH k newPosition gUpper 1 hcapUpper
    (fun x hx => by simpa using hdomUpper x hx)
  have hl := market.signed_put_bound μ hiH k (fun j => -newPosition j) gLower (-1) hcapLower
    (fun x hx => by simpa using hdomLower x hx)
  have hneg : dot (fun j => -newPosition j) (market.newPutValues k μ) =
      -(dot newPosition (market.newPutValues k μ)) := by simp [dot, Finset.sum_neg_distrib]
  rw [one_mul] at hu
  rw [neg_one_mul, hneg] at hl
  obtain ⟨hlo, hup⟩ := dot_bounds_on_quote_box newPosition _ bid ask hbox
  exact ⟨by linarith, by linarith⟩

end DufetelleMath.MathematicalFinance.OneFixingMarket
