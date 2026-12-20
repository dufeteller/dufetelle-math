import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! A bounded Borel payoff as the terminal functional on a density pivot. -/

open Filter MeasureTheory InnerProductSpace
open scoped ENNReal RealInnerProductSpace

set_option autoImplicit false

namespace DufetelleMath.Analysis

variable {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]
local notation "H" => (Lp ℝ 2 μ : Type _)

/-- The terminal payoff is paired with the physical density relative to the
pivot measure. -/
noncomputable def densityPivotPayoff {f : Z → ℝ} (hf : MemLp f 2 μ) : H →L[ℝ] ℝ :=
  innerSL ℝ (hf.toLp f)

/-- The inner-product functional has the stated payoff supremum bound. -/
theorem norm_densityPivotPayoff_le {f : Z → ℝ} {M : ℝ} (hf : MemLp f 2 μ) (hM : 0 ≤ M)
    (hb : ∀ᵐ z ∂μ, ‖f z‖ ≤ M) : ‖densityPivotPayoff hf‖ ≤ M := by
  have hz : ∀ᵐ z ∂μ, ‖hf.toLp f z‖ ≤ M := by
    filter_upwards [hf.coeFn_toLp,hb] with z he hbound
    exact (congrArg norm he).le.trans hbound
  have hn : ‖hf.toLp f‖ ≤ M := by
    simpa only [measureUnivNNReal,measure_univ,ENNReal.toNNReal_one,NNReal.coe_one,Real.one_rpow,one_mul] using
      Lp.norm_le_of_ae_bound hM hz
  calc
    ‖densityPivotPayoff hf‖ ≤ ‖innerSL ℝ (E := H)‖*‖hf.toLp f‖ := (innerSL ℝ).le_opNorm _
    _ ≤ 1*‖hf.toLp f‖ := mul_le_mul_of_nonneg_right (norm_innerSL_le (𝕜 := ℝ) (E := H)) (norm_nonneg _)
    _ ≤ M := (one_mul _).le.trans hn

/-- Pairing with a nonnegative measurable density in the pivot is exactly
the payoff integral under the corresponding physical measure. -/
theorem densityPivotPayoff_eq_integral {f p : Z → ℝ} (hf : MemLp f 2 μ) (hp : MemLp p 2 μ)
    (hpMeas : Measurable p) (hNonneg : ∀ᵐ z ∂μ, 0 ≤ p z) :
    densityPivotPayoff hf (hp.toLp p) = ∫ z, f z ∂μ.withDensity (ENNReal.ofReal ∘ p) := by
  change ⟪hf.toLp f,hp.toLp p⟫_ℝ = ∫ z, f z ∂μ.withDensity (fun z => ENNReal.ofReal (p z))
  rw [L2.inner_def,integral_withDensity_eq_integral_toReal_smul (μ := μ) hpMeas.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) f]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp,hp.coeFn_toLp,hNonneg] with z h₁ h₂ h₀
  rw [h₁,h₂,Real.inner_apply,ENNReal.toReal_ofReal h₀,smul_eq_mul]
  ring

end DufetelleMath.Analysis
