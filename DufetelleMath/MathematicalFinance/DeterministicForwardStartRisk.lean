import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

/-! The reference forward-start risk for a deterministic variance clock. -/

open MeasureTheory Set

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

/-- Under a deterministic variance clock the forward-start premium is
the ATM price evaluated at the difference of the two inferred total
variances. Its derivative uses exactly two cumulative price directions. -/
theorem hasFDerivAt_deterministic_forwardStart_put
    (F G : ℝ → ℝ) (p₁ p₂ a b c : ℝ)
    (h₁ : HasDerivAt G a p₁) (h₂ : HasDerivAt G b p₂)
    (hF : HasDerivAt F c (G p₂-G p₁)) :
    HasFDerivAt (fun p : ℝ × ℝ => F (G p.2-G p.1))
      (c • (b • ContinuousLinearMap.snd ℝ ℝ ℝ-a • ContinuousLinearMap.fst ℝ ℝ ℝ)) (p₁,p₂) := by
  let L₁ := ContinuousLinearMap.fst ℝ ℝ ℝ
  let L₂ := ContinuousLinearMap.snd ℝ ℝ ℝ
  have ha := h₁.comp_hasFDerivAt (p₁,p₂) L₁.hasFDerivAt
  have hb := h₂.comp_hasFDerivAt (p₁,p₂) L₂.hasFDerivAt
  exact hF.comp_hasFDerivAt (p₁,p₂) (hb.sub ha)

/-- For a signed rate shock relative to the reference premium measure,
the derivative above has a two-step density, with one constant before
the forward start and a second constant after it. -/
theorem deterministic_forwardStart_put_priceMeasure_density
    (μ : Measure ℝ) (y : ℝ → ℝ) {a b T c d₁ d₂ : ℝ}
    (hab : a ≤ b) (hbT : b ≤ T)
    (h₁ : IntegrableOn y (Ioc a b) μ) (h₂ : IntegrableOn y (Ioc b T) μ) :
    c*(d₂*(∫ u in Ioc a T, y u ∂μ)-d₁*(∫ u in Ioc a b, y u ∂μ)) =
      (∫ u in Ioc a b, c*(d₂-d₁)*y u ∂μ)+(∫ u in Ioc b T, c*d₂*y u ∂μ) := by
  have hDisj : Disjoint (Ioc a b) (Ioc b T) := Ioc_disjoint_Ioc_of_le le_rfl
  have hUnion : Ioc a b ∪ Ioc b T = Ioc a T := Ioc_union_Ioc_eq_Ioc hab hbT
  rw [← hUnion,setIntegral_union hDisj measurableSet_Ioc h₁ h₂,integral_const_mul,integral_const_mul]
  ring

end DufetelleMath.MathematicalFinance
