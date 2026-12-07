import Foundations.Optimization.ConvexEnvelopeLipschitz
import Examples.ArchivedSPXRibbons.Common

/-! Stability of the SPX common-marginal value with respect to the coupon rate. -/

open Set MeasureTheory

namespace DufetelleMath.Examples.ArchivedSPXPrimal.Coupon

open MathematicalFinance Optimization ConvexEnvelope

private theorem exposure_bounds {first last : Fixing} {Ω : Type*} [MeasurableSpace Ω]
    (μ : FixingLaw first last Ω) (hd : 0 ≤ last.discount) :
    μ.price (exposure first last) ∈ Icc (0 : ℝ) (last.discount : ℝ) := by
  let _ : IsProbabilityMeasure μ.law := μ.probability
  have hdR : 0 ≤ (last.discount : ℝ) := Rat.cast_nonneg.mpr hd
  have hpoint (x y : ℝ) : (exposure first last).value x y ∈ Icc (0 : ℝ) (last.discount : ℝ) := by
    by_cases hx : (4400 : ℝ) / (first.forward : ℝ) ≤ x <;>
      by_cases hy : (3960 : ℝ) / (last.forward : ℝ) ≤ y <;>
      simp [exposure, ThresholdPayoff.value, hx, hy, hdR]
  have hi := ThresholdPayoff.integrable_value μ.initial_measurable μ.terminal_measurable
    μ.terminal_integrable (exposure first last)
  unfold FixingLaw.price
  refine ⟨integral_nonneg (fun ω => (hpoint (μ.initial ω) (μ.terminal ω)).1), ?_⟩
  have h := integral_mono hi (integrable_const (last.discount : ℝ))
    (fun ω => (hpoint (μ.initial ω) (μ.terminal ω)).2)
  simpa using h

/-- The coupon dependence of the common-marginal diameter is Lipschitz with
constant equal to the last fixing's discount, as in §57.2. -/
theorem value_abs_sub_le {first last : Fixing} [Nonempty (Pair first last)]
    (hd : 0 ≤ last.discount) (u : ℝ) (hupper : ∀ p : Pair first last, p.line.eval 0 ≤ u) (x y : ℝ) :
    |value first last x - value first last y| ≤ (last.discount : ℝ) * |x - y| := by
  apply familyValue_abs_sub_le Pair.line (last.discount : ℝ) u _ hupper
  intro p
  let _ : MeasurableSpace p.Ω := p.measurableSpace
  have h₁ := exposure_bounds p.high hd
  have h₂ := exposure_bounds p.low hd
  change |p.high.price (exposure first last) - p.low.price (exposure first last)| ≤ _
  exact abs_le.mpr ⟨by linarith [h₁.1, h₂.2], by linarith [h₁.2, h₂.1]⟩

end DufetelleMath.Examples.ArchivedSPXPrimal.Coupon
