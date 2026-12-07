import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# The locked boundary in V13, §56.3

A zero put at the forward, together with the forward constraint, pins
the law at the strike. The strict digital at that strike is therefore
zero, even though its left limit is one.
-/

namespace DufetelleMath.MathematicalFinance

open MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- A zero put at the mean forces concentration at its strike. -/
theorem ae_eq_strike_of_zero_put {X : Ω → ℝ} {k : ℝ} (hX : Integrable X μ)
    (hmean : ∫ ω, X ω ∂μ = k)
    (hput : ∫ ω, max (k - X ω) 0 ∂μ = 0) : X =ᵐ[μ] fun _ => k := by
  have hint : Integrable (fun ω => max (k - X ω) 0) μ :=
    ((integrable_const k).sub hX).sup (integrable_const 0)
  have hz : (fun ω => max (k - X ω) 0) =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun ω => le_max_right (k - X ω) 0) hint).mp hput
  have hle : (fun _ : Ω => k) ≤ᵐ[μ] X := by
    filter_upwards [hz] with ω hω
    exact sub_nonpos.mp ((le_max_left (k - X ω) 0).trans_eq hω)
  have hintEq : (∫ _ : Ω, k ∂μ) = ∫ ω, X ω ∂μ := by simp [hmean]
  exact ((integral_eq_iff_of_ae_le (integrable_const k) hX hle).mp hintEq).symm

/-- At the pinned strike the physical strict digital takes its actual value, zero. -/
theorem strictDigital_price_eq_zero_of_zero_put {X : Ω → ℝ} {k : ℝ} (hX : Integrable X μ)
    (hmean : ∫ ω, X ω ∂μ = k)
    (hput : ∫ ω, max (k - X ω) 0 ∂μ = 0) :
    (∫ ω, (if X ω < k then (1 : ℝ) else 0) ∂μ) = 0 := by
  have hXk := ae_eq_strike_of_zero_put hX hmean hput
  have hdigital : (fun ω => if X ω < k then (1 : ℝ) else 0) =ᵐ[μ] 0 := by
    filter_upwards [hXk] with ω hω
    simp [hω]
  rw [integral_congr_ae hdigital]
  simp

/-- Both fixing coordinates in the boundary example are pinned at one. -/
theorem pair_ae_eq_one_of_zero_unit_puts {X Y : Ω → ℝ}
    (hX : Integrable X μ) (hY : Integrable Y μ)
    (hmeanX : ∫ ω, X ω ∂μ = 1) (hmeanY : ∫ ω, Y ω ∂μ = 1)
    (hputX : ∫ ω, max (1 - X ω) 0 ∂μ = 0)
    (hputY : ∫ ω, max (1 - Y ω) 0 ∂μ = 0) :
    (fun ω => (X ω, Y ω)) =ᵐ[μ] fun _ => (1, 1) := by
  filter_upwards [ae_eq_strike_of_zero_put hX hmeanX hputX,
    ae_eq_strike_of_zero_put hY hmeanY hputY] with ω hx hy
  exact Prod.ext hx hy

end DufetelleMath.MathematicalFinance
