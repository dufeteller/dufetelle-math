/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Optimization.RationalCertificate
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Expectations of semi-static hedges

A bounded position chosen from the first fixing has zero expected trading
gain under the martingale equation. The price bound for a pointwise hedge
therefore uses cash, the initial forward and the signed bid–ask costs only.
-/

open MeasureTheory
open scoped BigOperators

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Optimization

/-- Undiscounted put payoff at a fixing. -/
def putPayoff (strike x : ℝ) : ℝ := max (strike - x) 0

theorem integrable_putPayoff {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {X : Ω → ℝ} (hX : Integrable X μ) (k : ℝ) :
    Integrable (fun ω => putPayoff k (X ω)) μ :=
  ((integrable_const k).sub hX).sup (integrable_const 0)

/-- Static cash, a forward exposure and a strip of traded payoffs. -/
def staticHedge {Ω I : Type*} [Fintype I] (cash slope : ℝ)
    (position : I → ℝ) (X : Ω → ℝ) (instrument : I → Ω → ℝ) (ω : Ω) : ℝ :=
  cash + slope * X ω + ∑ i, position i * instrument i ω

theorem integrable_staticHedge {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] {μ : Measure Ω}
    [IsFiniteMeasure μ] {X : Ω → ℝ} {instrument : I → Ω → ℝ}
    (hX : Integrable X μ) (hi : ∀ i, Integrable (instrument i) μ)
    (cash slope : ℝ) (position : I → ℝ) :
    Integrable (staticHedge cash slope position X instrument) μ :=
  ((integrable_const cash).add (hX.const_mul slope)).add
    (integrable_finsetSum Finset.univ fun i _ => (hi i).const_mul (position i))

/-- Evaluate the actual expectation of cash, forward exposure and the finite strip. -/
theorem integral_staticHedge {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} {instrument : I → Ω → ℝ}
    (hX : Integrable X μ) (hi : ∀ i, Integrable (instrument i) μ)
    (cash slope : ℝ) (position : I → ℝ) :
    ∫ ω, staticHedge cash slope position X instrument ω ∂μ =
      cash + slope * (∫ ω, X ω ∂μ) + ∑ i, position i * ∫ ω, instrument i ω ∂μ := by
  have hadd := integral_add ((integrable_const cash).add (hX.const_mul slope))
    (integrable_finsetSum Finset.univ fun i _ => (hi i).const_mul (position i))
  have hlinear :=
    congrArg₂ (· + ·) (integral_add (integrable_const cash) (hX.const_mul slope))
      (integral_finsetSum Finset.univ fun i _ => (hi i).const_mul (position i))
  simpa [staticHedge, Pi.add_apply, integral_const, integral_const_mul] using hadd.trans hlinear

/-- The expected static payoff is bounded by the signed prices of its positions. -/
theorem integral_staticHedge_le {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} {instrument : I → Ω → ℝ} {forward : ℝ}
    (hX : Integrable X μ) (hforward : ∫ ω, X ω ∂μ = forward)
    (hi : ∀ i, Integrable (instrument i) μ)
    (cash slope : ℝ) (position : I → ℝ) (quote : I → Interval ℝ) {cap : I → ℝ}
    (hquote : ∀ i, (quote i).Contains (∫ ω, instrument i ω ∂μ))
    (hcap : ∀ i, (quote i).support (position i) = some (cap i)) :
    ∫ ω, staticHedge cash slope position X instrument ω ∂μ ≤
      cash + slope * forward + ∑ i, cap i := by
  rw [integral_staticHedge hX hi, hforward]
  exact add_le_add_right (Finset.sum_le_sum fun i _ =>
    (quote i).mul_le_of_support_eq_some (hquote i) (hcap i)) _

section Dynamic

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  {X Y : Ω → ℝ} {Δ : ℝ → ℝ}

omit [IsFiniteMeasure μ] in
/-- The gain of a bounded position chosen at the first fixing is integrable. -/
theorem integrable_fixing_gain (hX : Measurable X) (hiX : Integrable X μ) (hiY : Integrable Y μ)
    (hΔ : Measurable Δ) {C : ℝ} (hbound : ∀ᵐ ω ∂μ, ‖Δ (X ω)‖ ≤ C) :
    Integrable (fun ω => Δ (X ω) * (Y ω - X ω)) μ :=
  (hiY.sub hiX).bdd_mul (hΔ.comp hX).aestronglyMeasurable hbound

/-- The discrete trading gain cancels in expectation for any bounded measurable first-fixing position. -/
theorem integral_fixing_gain_eq_zero (hX : Measurable X) (hiX : Integrable X μ) (hiY : Integrable Y μ)
    (hΔ : Measurable Δ) {C : ℝ} (hbound : ∀ᵐ ω ∂μ, ‖Δ (X ω)‖ ≤ C)
    (hmart : μ[Y | MeasurableSpace.comap X inferInstance] =ᵐ[μ] X) :
    ∫ ω, Δ (X ω) * (Y ω - X ω) ∂μ = 0 := by
  have hm : MeasurableSpace.comap X Real.measurableSpace ≤ mΩ := hX.comap_le
  have hΔm : StronglyMeasurable[MeasurableSpace.comap X Real.measurableSpace] (Δ ∘ X) :=
    (hΔ.comp (comap_measurable X)).stronglyMeasurable
  have hΔbase : AEStronglyMeasurable (Δ ∘ X) μ := (hΔ.comp hX).aestronglyMeasurable
  have hΔY := hiY.bdd_mul hΔbase hbound
  have hΔX := hiX.bdd_mul hΔbase hbound
  have hPull := condExp_mul_of_stronglyMeasurable_left hΔm hΔY hiY
  have heq : μ[(fun ω => Δ (X ω) * Y ω) | MeasurableSpace.comap X Real.measurableSpace] =ᵐ[μ]
      fun ω => Δ (X ω) * X ω := hPull.trans (hmart.mono fun ω hω => by
        change Δ (X ω) * (μ[Y | MeasurableSpace.comap X Real.measurableSpace]) ω =
          Δ (X ω) * X ω
        rw [hω])
  have hint : ∫ ω, Δ (X ω) * Y ω ∂μ = ∫ ω, Δ (X ω) * X ω ∂μ := by
    exact (integral_condExp hm).symm.trans (integral_congr_ae heq)
  simp_rw [mul_sub]
  simpa [Function.comp_def, hint] using integral_sub hΔY hΔX

end Dynamic

/-- Integrated semi-static domination, with the discrete gain canceled by martingality.
Use a signed target payoff to obtain either an upper or a lower price certificate. -/
theorem semiStatic_upper_bound {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X Y payoff : Ω → ℝ} {instrument : I → Ω → ℝ} {forward : ℝ}
    (hX : Measurable X) (hiX : Integrable X μ) (hiY : Integrable Y μ)
    (hforward : ∫ ω, X ω ∂μ = forward)
    (hmart : μ[Y | MeasurableSpace.comap X inferInstance] =ᵐ[μ] X)
    (hi : ∀ i, Integrable (instrument i) μ) (hp : Integrable payoff μ)
    (cash slope : ℝ) (position : I → ℝ) (quote : I → Interval ℝ) {cap : I → ℝ}
    (hquote : ∀ i, (quote i).Contains (∫ ω, instrument i ω ∂μ))
    (hcap : ∀ i, (quote i).support (position i) = some (cap i))
    {Δ : ℝ → ℝ} (hΔ : Measurable Δ) {C : ℝ} (hbound : ∀ᵐ ω ∂μ, ‖Δ (X ω)‖ ≤ C)
    (hdom : ∀ᵐ ω ∂μ, payoff ω ≤ staticHedge cash slope position X instrument ω +
      Δ (X ω) * (Y ω - X ω)) :
    ∫ ω, payoff ω ∂μ ≤ cash + slope * forward + ∑ i, cap i := by
  have hstatic := integrable_staticHedge hiX hi cash slope position
  have hgain := integrable_fixing_gain hX hiX hiY hΔ hbound
  calc
    _ ≤ ∫ ω, (staticHedge cash slope position X instrument ω + Δ (X ω) * (Y ω - X ω)) ∂μ :=
      integral_mono_ae hp (hstatic.add hgain) hdom
    _ = ∫ ω, staticHedge cash slope position X instrument ω ∂μ := by
      rw [integral_add hstatic hgain, integral_fixing_gain_eq_zero hX hiX hiY hΔ hbound hmart, add_zero]
    _ ≤ _ := integral_staticHedge_le hiX hforward hi cash slope position quote hquote hcap

/-- The two-fixing put case of V13, equation (18).
A label chooses its fixing, so the two put strips may have unrelated strikes. -/
theorem twoFixing_put_hedge_upper {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X Y : Ω → ℝ} (H : ℝ → ℝ → ℝ)
    (hX : Measurable X) (hiX : Integrable X μ) (hiY : Integrable Y μ)
    (hnonneg : ∀ᵐ ω ∂μ, 0 ≤ X ω ∧ 0 ≤ Y ω)
    (hforward : ∫ ω, X ω ∂μ = 1)
    (hmart : μ[Y | MeasurableSpace.comap X inferInstance] =ᵐ[μ] X)
    (hp : Integrable (fun ω => H (X ω) (Y ω)) μ)
    (strike : I → ℝ) (last : I → Bool) (cash slope sign : ℝ)
    (position : I → ℝ) (quote : I → Interval ℝ) {cap : I → ℝ}
    (hquote : ∀ i, (quote i).Contains
      (∫ ω, putPayoff (strike i) (if last i then Y ω else X ω) ∂μ))
    (hcap : ∀ i, (quote i).support (position i) = some (cap i))
    {Δ : ℝ → ℝ} (hΔ : Measurable Δ) {C : ℝ} (hbound : ∀ᵐ ω ∂μ, ‖Δ (X ω)‖ ≤ C)
    (hdom : ∀ x y, 0 ≤ x → 0 ≤ y →
      sign * H x y ≤ cash + slope * x +
        (∑ i, position i * putPayoff (strike i) (if last i then y else x)) + Δ x * (y - x)) :
    sign * (∫ ω, H (X ω) (Y ω) ∂μ) ≤ cash + slope + ∑ i, cap i := by
  let instrument (i : I) (ω : Ω) := putPayoff (strike i) (if last i then Y ω else X ω)
  have hi (i : I) : Integrable (instrument i) μ := by
    cases hlast : last i
    · simpa [instrument, hlast] using integrable_putPayoff hiX (strike i)
    · simpa [instrument, hlast] using integrable_putPayoff hiY (strike i)
  have hdom' : ∀ᵐ ω ∂μ, sign * H (X ω) (Y ω) ≤
      staticHedge cash slope position X instrument ω + Δ (X ω) * (Y ω - X ω) :=
    hnonneg.mono fun ω hω => hdom (X ω) (Y ω) hω.1 hω.2
  simpa [integral_const_mul] using semiStatic_upper_bound hX hiX hiY hforward hmart
    hi (hp.const_mul sign) cash slope position quote hquote hcap hΔ hbound hdom'

end DufetelleMath.MathematicalFinance
