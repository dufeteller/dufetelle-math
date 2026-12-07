import DufetelleMath.MathematicalFinance.ThresholdPayoff
import Mathlib.MeasureTheory.Integral.IntegrableOn

/-! Integrability of finite threshold programs under integrable terminal prices. -/

open MeasureTheory

namespace DufetelleMath.MathematicalFinance.ThresholdPayoff

private theorem integrable_threshold {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Z : Ω → ℝ} (hz : Measurable Z) (k : ℝ) {f g : Ω → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) :
    Integrable (fun ω => if k ≤ Z ω then f ω else g ω) μ := by
  classical
  have h := Integrable.piecewise (s := {ω | k ≤ Z ω}) (measurableSet_le measurable_const hz)
    hf.integrableOn hg.integrableOn
  convert h using 1
  funext ω
  by_cases hh : k ≤ Z ω <;> simp [Set.piecewise, hh]

/-- A finite threshold contract is integrable under an integrable terminal price. -/
theorem integrable_value {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {X Y : Ω → ℝ} (hx : Measurable X) (hy : Measurable Y) (hiY : Integrable Y μ)
    (p : ThresholdPayoff) : Integrable (fun ω => p.value (X ω) (Y ω)) μ := by
  induction p with
  | affine c m => exact (integrable_const (c : ℝ)).add (hiY.const_mul (m : ℝ))
  | initialAtLeast k lo hi hlo hhi => exact integrable_threshold hx (k : ℝ) hhi hlo
  | terminalAtLeast k lo hi hlo hhi => exact integrable_threshold hy (k : ℝ) hhi hlo

end DufetelleMath.MathematicalFinance.ThresholdPayoff
