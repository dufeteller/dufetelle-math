import Foundations.Analysis.DensityPivotLawContinuity
import Foundations.Analysis.BochnerScalarMultiplication

/-! Continuous laws for relative pivots with a time-dependent bounded reference weight. -/

open Filter MeasureTheory
open scoped ENNReal

set_option autoImplicit false

namespace DufetelleMath.Analysis

variable {Θ Z : Type*} [TopologicalSpace Θ] [MeasurableSpace Z]
  {μ ω : Measure Z} [IsProbabilityMeasure μ]

/-- Narrow continuity and continuity of all square-integrable payoff expectations
follow also with a time-dependent reference density continuous in `L^∞`. -/
theorem continuous_integral_of_weightedRelativeDensityPivot {C : ℝ≥0∞} (hC : C ≠ ⊤) (hμ : μ ≤ C • ω)
    (b : C(Θ,Lp ℝ ⊤ μ)) (u : C(Θ,Lp ℝ 2 ω)) (ρ : Θ → Measure Z)
    (hρ : ∀ t, ∃ d r : Z → ℝ, Measurable d ∧ Measurable r ∧ d =ᵐ[μ] b t ∧ r =ᵐ[ω] u t ∧
      (∀ᵐ z ∂μ, 0 ≤ d z ∧ 0 ≤ 1+r z) ∧
      ρ t = (μ.withDensity (ENNReal.ofReal ∘ d)).withDensity (fun z => ENNReal.ofReal (1+r z)))
    {f : Z → ℝ} (hf : MemLp f 2 μ) : Continuous (fun t => ∫ z, f z ∂ρ t) := by
  let J := Lp.LpToLpOfMeasureLeSMul (E := ℝ) (p := 2) hC hμ
  let hOne : MemLp (fun _ : Z => (1 : ℝ)) 2 μ := memLp_const _
  let one := hOne.toLp (fun _ : Z => (1 : ℝ))
  let v (t : Θ) := bochnerScalarMul (b t) (one+J (u t))-one
  have hv : Continuous v := by
    have h₀ : Continuous (fun t => one+J (u t)) := continuous_const.add (J.continuous.comp u.continuous)
    exact ((bochnerScalarMul.continuous.comp b.continuous).clm_apply h₀).sub continuous_const
  let w : C(Θ,Lp ℝ 2 μ) := ⟨v,hv⟩
  have h₁ : μ ≤ (1 : ℝ≥0∞) • μ := by rw [one_smul]
  apply continuous_integral_of_relativeDensityPivot ENNReal.one_ne_top h₁ w ρ _ hf
  intro t
  obtain ⟨d,r,hD,hR,hd,hr,hPos,hLaw⟩ := hρ t
  let q (z : Z) := d z*(1+r z)-1
  have hQ : Measurable q := (hD.mul (measurable_const.add hR)).sub_const 1
  have hR' : J (u t) =ᵐ[μ] r := (Lp.coeFn_LpToLpOfMeasureLeSMul hC hμ (u t)).trans
    ((Measure.absolutelyContinuous_of_le_smul hμ).ae_eq hr.symm)
  have hCoef : q =ᵐ[μ] v t := by
    filter_upwards [Lp.coeFn_sub (bochnerScalarMul (b t) (one+J (u t))) one,
      bochnerScalarMul_ae (b t) (one+J (u t)),Lp.coeFn_add one (J (u t)),
      hOne.coeFn_toLp,hd,hR'] with z hSub hProd hAdd hOneZ hb hRJ
    change q z = (bochnerScalarMul (b t) (one+J (u t))-one) z
    rw [hSub,Pi.sub_apply,hProd,hAdd,Pi.add_apply,← hb,hRJ,show one z = 1 from hOneZ,smul_eq_mul]
  have hRewrite (z : Z) : 1+q z = d z*(1+r z) := by dsimp [q]; ring
  refine ⟨q,hQ,hCoef,hPos.mono (fun z hz => (hRewrite z).symm ▸ mul_nonneg hz.1 hz.2),?_⟩
  let d₀ := ENNReal.ofReal ∘ d
  let d₁ (z : Z) := ENNReal.ofReal (1+r z)
  have hd₀ : Measurable d₀ := hD.ennreal_ofReal
  have hd₁ : Measurable d₁ := (measurable_const.add hR).ennreal_ofReal
  calc
    ρ t = (μ.withDensity d₀).withDensity d₁ := hLaw
    _ = μ.withDensity (d₀*d₁) := (withDensity_mul μ hd₀ hd₁).symm
    _ = μ.withDensity (fun z => ENNReal.ofReal (1+q z)) := by
      apply withDensity_congr_ae
      filter_upwards [hPos] with z hz
      change ENNReal.ofReal (d z)*ENNReal.ofReal (1+r z) = ENNReal.ofReal (1+q z)
      rw [hRewrite,ENNReal.ofReal_mul hz.1]

end DufetelleMath.Analysis
