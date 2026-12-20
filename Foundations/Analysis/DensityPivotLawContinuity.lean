import Foundations.Analysis.DensityPivotPayoff

/-! Continuous integrals of the probability law represented by a continuous relative pivot. -/

open Filter MeasureTheory
open scoped ENNReal

set_option autoImplicit false

namespace DufetelleMath.Analysis

variable {Θ Z : Type*} [TopologicalSpace Θ] [MeasurableSpace Z]
  {μ ω : Measure Z} [IsProbabilityMeasure μ]

/-- A continuous square-integrable density correction has continuous payoff integrals
when the reference probability is dominated by the pivot measure. The test only needs
to be square-integrable for the reference probability. -/
theorem continuous_integral_of_relativeDensityPivot {C : ℝ≥0∞} (hC : C ≠ ⊤) (hμ : μ ≤ C • ω)
    (u : C(Θ,Lp ℝ 2 ω)) (ρ : Θ → Measure Z)
    (hρ : ∀ t, ∃ r : Z → ℝ, Measurable r ∧ r =ᵐ[ω] u t ∧
      (∀ᵐ z ∂μ, 0 ≤ 1+r z) ∧ ρ t = μ.withDensity (fun z => ENNReal.ofReal (1+r z)))
    {f : Z → ℝ} (hf : MemLp f 2 μ) : Continuous (fun t => ∫ z, f z ∂ρ t) := by
  let J := Lp.LpToLpOfMeasureLeSMul (E := ℝ) (p := 2) hC hμ
  let hOne : MemLp (fun _ : Z => (1 : ℝ)) 2 μ := memLp_const _
  let p (t : Θ) := hOne.toLp _+J (u t)
  have hp : Continuous p := continuous_const.add (J.continuous.comp u.continuous)
  have h (t : Θ) : (∫ z, f z ∂ρ t) = densityPivotPayoff hf (p t) := by
    obtain ⟨r,hMeas,hr,hPos,hLaw⟩ := hρ t
    have hDom := Measure.absolutelyContinuous_of_le_smul hμ
    have hR : J (u t) =ᵐ[μ] r := (Lp.coeFn_LpToLpOfMeasureLeSMul hC hμ (u t)).trans (hDom.ae_eq hr.symm)
    have hr₂ : MemLp r 2 μ := (Lp.memLp (J (u t))).ae_eq hR
    have hR₂ : hr₂.toLp r = J (u t) := by
      apply Lp.ext
      exact hr₂.coeFn_toLp.trans hR.symm
    have hp₂ : (hOne.add hr₂).toLp (fun z => (1 : ℝ)+r z) = p t := by
      calc
        _ = hOne.toLp _+hr₂.toLp r := MemLp.toLp_add hOne hr₂
        _ = p t := congrArg (fun v : Lp ℝ 2 μ => hOne.toLp _+v) hR₂
    rw [hLaw,← hp₂]
    exact (densityPivotPayoff_eq_integral hf (hOne.add hr₂) (measurable_const.add hMeas) hPos).symm
  exact ((densityPivotPayoff hf).continuous.comp hp).congr (fun t => (h t).symm)

end DufetelleMath.Analysis
