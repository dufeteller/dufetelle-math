import DufetelleMath.MathematicalFinance.CIRPhysicalDensityFactorMoments
import Foundations.Analysis.DensityPivotPayoff

/-! Quantitative factor moments of the law represented in the global CIR pivot. -/

open Filter InnerProductSpace MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

/-- The factor-moment bound is uniform over price laws and uses only the
physical density norm and the corresponding square moment of the gamma law. -/
theorem abs_cirPhysicalDensity_factor_moment_le {ν rate : ℝ}
    (hν : 0 < ν) (hr : 0 < rate) (Q : Measure ℝ) [IsProbabilityMeasure Q]
    (p : ℝ × ℝ → ℝ) (hp : Measurable p) (n : ℕ)
    (hp₂ : MemLp p 2 (Q.prod (gammaMeasure ν rate)))
    (hpos : ∀ᵐ z ∂Q.prod (gammaMeasure ν rate), 0 ≤ p z) :
    let μ := Q.prod (gammaMeasure ν rate)
    |∫ z, z.2^n ∂μ.withDensity (ENNReal.ofReal ∘ p)| ≤
      Real.sqrt (∫ y, y^(2*n) ∂gammaMeasure ν rate)*‖hp₂.toLp p‖ := by
  intro μ
  let γ := gammaMeasure ν rate
  let _ : IsProbabilityMeasure γ := isProbabilityMeasure_gammaMeasure hν hr
  let F (z : ℝ × ℝ) := z.2^n
  have hγ : Integrable (fun y : ℝ => (y^n)^2) γ := by
    rw [← show (fun y : ℝ => y^(n*2)) = (fun y : ℝ => (y^n)^2) from funext (fun y => pow_mul y n 2)]
    simpa only [Real.rpow_natCast] using DufetelleMath.Probability.integrable_gammaMeasure_rpow
      hν hr (show 0 < ν+(↑(n*2) : ℝ) from add_pos_of_pos_of_nonneg hν (by positivity))
  have hF : MemLp F 2 μ := by
    refine (memLp_two_iff_integrable_sq (measurable_snd.pow_const n).aestronglyMeasurable).mpr ?_
    simpa only [one_mul] using (integrable_const (1 : ℝ)).mul_prod hγ
  let f₂ := hF.toLp F
  have hsq : ‖f₂‖^2 = ∫ y, y^(2*n) ∂γ := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    have he : (∫ z, ⟪f₂ z,f₂ z⟫_ℝ ∂μ) = ∫ z, F z^2 ∂μ := by
      apply integral_congr_ae
      filter_upwards [hF.coeFn_toLp] with z hz
      change f₂ z = F z at hz
      rw [hz,Real.inner_apply,pow_two]
    rw [he]
    have hProd := integral_prod_mul (μ := Q) (ν := γ) (fun _ : ℝ => (1 : ℝ)) (fun y : ℝ => (y^n)^2)
    have hRep : (fun z : ℝ × ℝ => F z^2) = fun z => (1 : ℝ)*(z.2^n)^2 := funext (fun z => (one_mul _).symm)
    rw [hRep,hProd,integral_const,probReal_univ,one_smul,one_mul]
    apply integral_congr_ae (ae_of_all _ fun y => ?_)
    rw [← pow_mul,Nat.mul_comm n 2]
  have hn : ‖f₂‖ = Real.sqrt (∫ y, y^(2*n) ∂γ) :=
    (Real.sqrt_sq (norm_nonneg f₂)).symm.trans (congrArg Real.sqrt hsq)
  have he := densityPivotPayoff_eq_integral hF hp₂ hp hpos
  change ⟪f₂,hp₂.toLp p⟫_ℝ = ∫ z, F z ∂μ.withDensity (ENNReal.ofReal ∘ p) at he
  rw [← he,← hn]
  exact abs_real_inner_le_norm _ _

end DufetelleMath.MathematicalFinance
