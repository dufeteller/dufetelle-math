import DufetelleMath.MathematicalFinance.HestonRealReservePrice
import Mathlib.Probability.Independence.Basic

/-! Averaged real prices under the independent reserve representation. -/

open Filter MeasureTheory ProbabilityTheory

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace DufetelleMath.MathematicalFinance

/-- The two log increments built from a factor realization and two real reserves. -/
noncomputable def hestonRealReserveIncrements {Ω : Type*}
    (ρ a b : ℝ) (A₁ A₂ Z₁ Z₂ : Ω → ℝ) (w : Ω) (z : ℝ × ℝ) : ℝ × ℝ :=
  (a*ρ*Z₁ w-a^2*A₁ w/2+a*Real.sqrt ((1-ρ^2)*A₁ w)*z.1,
   b*ρ*Z₂ w-b^2*A₂ w/2+b*Real.sqrt ((1-ρ^2)*A₂ w)*z.2)

/-- The restriction of the averaged complex bidisk price to positive
real multipliers is exactly the payoff expectation for independent reserves. -/
theorem integral_hestonBidiskPrice_ofReal_eq_independent_reserve
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ρ a b B : ℝ} (hρ : 0 < 1-ρ^2) (ha : 0 < a) (hb : 0 < b)
    {A₁ A₂ Z₁ Z₂ : Ω → ℝ}
    (hA₁ : Measurable A₁) (hA₂ : Measurable A₂) (hZ₁ : Measurable Z₁) (hZ₂ : Measurable Z₂)
    (hPos₁ : ∀ᵐ w ∂μ, 0 < A₁ w) (hPos₂ : ∀ᵐ w ∂μ, 0 < A₂ w)
    (φ : ℝ × ℝ → ℂ) (hφ : Measurable φ) (hB : ∀ z, ‖φ z‖ ≤ B) :
    (∫ w, hestonConditionalIncrementProductPayoff φ ρ (A₁ w) (A₂ w) (Z₁ w) (Z₂ w) (a : ℂ) (b : ℂ) ∂μ) =
      ∫ x : Ω × (ℝ × ℝ), φ (hestonRealReserveIncrements ρ a b A₁ A₂ Z₁ Z₂ x.1 x.2)
        ∂μ.prod ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
  let ν := (gaussianReal 0 1).prod (gaussianReal 0 1)
  let F (z : Ω × (ℝ × ℝ)) := φ (hestonRealReserveIncrements ρ a b A₁ A₂ Z₁ Z₂ z.1 z.2)
  have hF : Measurable F := by
    apply hφ.comp
    unfold hestonRealReserveIncrements
    fun_prop
  have hFin : Integrable F (μ.prod ν) :=
    (integrable_const B).mono' hF.aestronglyMeasurable (ae_of_all _ fun z => hB _)
  rw [show (∫ x, F x ∂μ.prod ν) = ∫ w, (∫ z, F (w,z) ∂ν) ∂μ from integral_prod F hFin]
  apply integral_congr_ae
  filter_upwards [hPos₁,hPos₂] with w hw₁ hw₂
  exact hestonConditionalIncrementProductPayoff_ofReal_eq_standard_reserves φ hφ hρ hw₁ hw₂ ha hb (Z₁ w) (Z₂ w)

end DufetelleMath.MathematicalFinance
