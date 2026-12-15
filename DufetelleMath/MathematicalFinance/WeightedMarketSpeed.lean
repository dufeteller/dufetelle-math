import DufetelleMath.MathematicalFinance.MarketCellMeasure
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Exact observations and variations in the initial weighted market. -/

open MeasureTheory Set
open scoped ENNReal NNReal

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

/-- After weighting the relative price-rate shock, the grid measures
its average under the weighted reference premium measure. -/
theorem weightedRelativePremiumIncrement_eq_average
    (p ref : StieltjesFunction ℝ) (w : ℝ → ℝ≥0) (hw : Measurable w) (y : ℝ → ℝ) {s t : ℝ}
    (hst : s ≤ t) (href : ref s < ref t)
    (hDensity : p.measure = ref.measure.withDensity
      (fun u => ENNReal.ofReal (1+(w u:ℝ)*y u)))
    (hy : IntegrableOn (fun u => (w u:ℝ)*y u) (Ioc s t) ref.measure)
    (hyPos : ∀ᵐ u ∂ref.measure.restrict (Ioc s t), 0 ≤ 1+(w u:ℝ)*y u) :
    let μ := ref.measure.withDensity (fun u => (w u:ℝ≥0∞))
    ((p t-p s)-(ref t-ref s))/μ.real (Ioc s t) =
      (∫ u in Ioc s t, y u ∂μ)/μ.real (Ioc s t) := by
  intro μ
  have hh := relativePremiumIncrement_eq_priceMeasureAverage p ref
    (fun u => (w u:ℝ)*y u) hst href hDensity hy hyPos
  have hScale : ref t-ref s ≠ 0 := (sub_pos.mpr href).ne'
  have hEq := congrArg (fun z : ℝ => z*(ref t-ref s)) hh
  simp only [div_mul_cancel₀ _ hScale] at hEq
  have hW : (∫ u in Ioc s t, y u ∂μ) = ∫ u in Ioc s t, (w u:ℝ)*y u ∂ref.measure := by
    exact setIntegral_withDensity_eq_setIntegral_smul hw y measurableSet_Ioc
  rw [hW,hEq]

/-- At one quoted strike, the relative variance parameter and the
relative weighted density correction enter multiplicatively. -/
theorem normalizedRelativePutSpeed (w z D : ℝ) (hw : w ≠ 0) :
    ((1+w*z)*(1+D)-1)/w = z+(1+w*z)*(D/w) := by
  field_simp [hw]
  ring

end DufetelleMath.MathematicalFinance
