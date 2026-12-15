import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic

/-! Factorization of a local variance response on separated basket supports. -/

open MeasureTheory

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

/-- If the active profile is one on the support of a basket and all
other profiles vanish there, its control factors out of the actual
weighted expectation exactly. -/
theorem integral_basketFlux_eq {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (s : Finset ι) (u : ι → ℝ) (β : ι → Ω → ℝ)
    (base φ : Ω → ℝ) {i : ι} (hi : i ∈ s)
    (hActive : ∀ ω, φ ω ≠ 0 → β i ω = 1)
    (hZero : ∀ j ∈ s, j ≠ i → ∀ ω, φ ω ≠ 0 → β j ω = 0) :
    (∫ ω, base ω*(1+∑ j ∈ s, u j*β j ω)*φ ω ∂μ) =
      (1+u i)*(∫ ω, base ω*φ ω ∂μ) := by
  rw [← integral_const_mul]
  apply integral_congr_ae
  apply ae_of_all
  intro ω
  by_cases h : φ ω = 0
  · simp [h]
  · have hSum : (∑ j ∈ s, u j*β j ω) = u i := by
      rw [Finset.sum_eq_single i]
      · simp only [hActive ω h,mul_one]
      · intro j hj hji
        rw [hZero j hj hji ω h,mul_zero]
      · exact fun hni => (hni hi).elim
    change base ω*(1+∑ j ∈ s, u j*β j ω)*φ ω = (1+u i)*(base ω*φ ω)
    rw [hSum]
    ring

/-- A nonnegative partition of profiles with sum at most one preserves
the variance contrast (1-r le v/v_* le 1+r). -/
theorem abs_basketControl_sum_le {ι : Type*} (s : Finset ι) (u β : ι → ℝ)
    {r : ℝ} (hr : 0 ≤ r)
    (hU : ∀ i ∈ s, |u i| ≤ r) (hβ : ∀ i ∈ s, 0 ≤ β i)
    (hSum : (∑ i ∈ s, β i) ≤ 1) :
    |∑ i ∈ s, u i*β i| ≤ r := by
  calc
    _ ≤ ∑ i ∈ s, |u i*β i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ s, r*β i := Finset.sum_le_sum fun i hi => by
      rw [abs_mul,abs_of_nonneg (hβ i hi)]
      exact mul_le_mul_of_nonneg_right (hU i hi) (hβ i hi)
    _ = r*(∑ i ∈ s, β i) := (Finset.mul_sum ..).symm
    _ ≤ r*1 := mul_le_mul_of_nonneg_left hSum hr
    _ = r := mul_one _

/-- Upper and lower bounds on the target basket speed enclose its
correction ratio in the box. -/
theorem basketFlux_correction_mem_box {N g r : ℝ} (hN : 0 < N)
    (hL : (1-r)*N ≤ g) (hU : g ≤ (1+r)*N) :
    |g/N-1| ≤ r := by
  have h₁ := (le_div_iff₀ hN).mpr hL
  have h₂ := (div_le_iff₀ hN).mpr hU
  exact abs_le.mpr ⟨by linarith only [h₁],by linarith only [h₂]⟩

end DufetelleMath.MathematicalFinance
