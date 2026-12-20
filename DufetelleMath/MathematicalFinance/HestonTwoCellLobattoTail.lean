import DufetelleMath.MathematicalFinance.HestonTwoCellPayoffs
import Foundations.Analysis.ChebyshevLobattoPhysicalTensorTail

/-! Published interpolation budget for the two quoted puts and the callable note. -/

open Filter MeasureTheory Metric Set
open scoped ENNReal

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

/-- The factor 16 in the bidisk price estimate gives the announced analytic
Lobatto derivative tail for each of the three exact price functions. -/
theorem hestonTwoCellPrice_lobatto_mixed_error_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {A₁ A₂ Z₁ Z₂ : Ω → ℝ}
    (hA₁ : Measurable A₁) (hA₂ : Measurable A₂) (hZ₁ : Measurable Z₁) (hZ₂ : Measurable Z₂)
    (hPos₁ : ∀ᵐ w ∂μ, 0 < A₁ w) (hPos₂ : ∀ᵐ w ∂μ, 0 < A₂ w)
    (hScore₁ : (∫⁻ w, ENNReal.ofReal (Real.exp ((Z₁ w)^2/(8*A₁ w))) ∂μ) ≤
      ENNReal.ofReal hestonDyadicScoreBound)
    (hScore₂ : (∫⁻ w, ENNReal.ofReal (Real.exp ((Z₂ w)^2/(8*A₂ w))) ∂μ) ≤
      ENNReal.ofReal hestonDyadicScoreBound)
    (hTime : (∫⁻ w, ENNReal.ofReal (Real.exp
      (3*hestonBidiskMomentRate*(1+4/25)^2*(A₁ w+A₂ w))) ∂μ) ≤
      ENNReal.ofReal (Real.exp ((1/25 : ℝ)+2*(1/25 : ℝ))))
    (f : ℝ × ℝ → ℝ) (hf : f = hestonFirstFixingPut ∨ f = hestonFinalFixingPut ∨ f = hestonCallableNote)
    {β d : ℝ} (hβ : 1 < β) (hd : 0 < d) (hFit : d*((β+β⁻¹)/2) < 4/25)
    {p : ℕ} (hp : 0 < p) (i j : ℕ) {a b : ℝ} (ha : |a-1| < d) (hb : |b-1| < d) :
    let P (a b : ℂ) := ∫ w, hestonConditionalIncrementProductPayoff (fun x => (f x : ℂ))
      (-7/10) (A₁ w) (A₂ w) (Z₁ w) (Z₂ w) a b ∂μ
    ‖iteratedDeriv j (fun z : ℝ => iteratedDeriv i (fun w : ℝ => P w z) a) b -
      iteratedDeriv j (fun z => iteratedDeriv i (fun w => ellipseLobattoVolatilityInterpolant P p d w z) a) b‖ ≤
      (128/d^(i+j))*(∑' k : ℕ × ℕ, if p < k.1 ∨ p < k.2 then
        (k.1 : ℝ)^(2*i)*(k.2 : ℝ)^(2*j)*(β⁻¹)^(k.1+k.2) else 0) := by
  intro P
  obtain ⟨hLeft,hRight,hBound⟩ := hestonTwoCellPrice_analytic_and_bound
    hA₁ hA₂ hZ₁ hZ₂ hPos₁ hPos₂ hScore₁ hScore₂ hTime f hf
  have h := norm_ellipseLobattoVolatilityInterpolant_mixed_error_le P hβ hd (H := 16) (by norm_num) hFit
    (fun z hz => (hLeft z hz).differentiableOn) (fun z hz => (hRight z hz).differentiableOn)
    (fun z hz w hw => (hBound z (ball_subset_closedBall hz) w (ball_subset_closedBall hw)).le) hp i j ha hb
  norm_num only [show (8 : ℝ)*16 = 128 by norm_num] at h
  exact h

end DufetelleMath.MathematicalFinance
