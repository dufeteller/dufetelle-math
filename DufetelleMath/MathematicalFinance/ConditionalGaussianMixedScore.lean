import DufetelleMath.MathematicalFinance.ConditionalGaussianPathScores
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Fixed-coordinate mixed score variations for Gaussian mean and variance. -/

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

/-- The two labeled directions can vary both the Gaussian location
and variance. The mixed density variation gives the first four
probabilists' Hermite polynomials with the prescribed coefficients. -/
theorem hasDerivAt_conditionalGaussianDensity_mixed_variance_score
    {μ v μu vu : ℝ → ℝ} {t x aW bW aUW bUW : ℝ}
    (hV : 0 < v t)
    (hμ : HasDerivAt μ (aW*Real.sqrt (v t)) t)
    (hv : HasDerivAt v (2*bW*v t) t)
    (hμu : HasDerivAt μu (aUW*Real.sqrt (v t)) t)
    (hvu : HasDerivAt vu (2*bUW*v t) t) :
    let σ := fun z => Real.sqrt (v z)
    let a := fun z => μu z/σ z
    let b := fun z => vu z/(2*v z)
    let g := fun z => (x-μ z)/σ z
    HasDerivAt (fun z =>
      conditionalGaussianDensity x (μ z) (σ z)*(a z*g z+b z*((g z)^2-1)))
      (conditionalGaussianDensity x (μ t) (σ t)*
        (aUW*g t+(bUW+a t*aW)*((g t)^2-1)+(a t*bW+aW*b t)*((g t)^3-3*g t)+
          b t*bW*((g t)^4-6*(g t)^2+3))) t := by
  intro σ a b g
  have hσT : 0 < σ t := Real.sqrt_pos.mpr hV
  have hσSq : (σ t)^2 = v t := Real.sq_sqrt hV.le
  have hσ : HasDerivAt σ (bW*σ t) t := by
    convert hv.sqrt hV.ne' using 1
    change bW*σ t = (2*bW*v t)/(2*σ t)
    field_simp [hσT.ne']
    linear_combination bW*hσSq
  have hμ₁ : HasDerivAt μ (aW*σ t) t := hμ
  have hP := hasDerivAt_conditionalGaussianDensity (r := x) hμ₁ hσ hσT
  have hP' : HasDerivAt (fun z => conditionalGaussianDensity x (μ z) (σ z))
      (conditionalGaussianDensity x (μ t) (σ t)*(aW*g t+bW*((g t)^2-1))) t := by
    convert hP using 1
    simp only [conditionalGaussianScore,g,mul_div_cancel_right₀ _ hσT.ne']
  have ha : HasDerivAt a (aUW-a t*bW) t := by
    convert hμu.div hσ hσT.ne' using 1
    change aUW-μu t/σ t*bW = (aUW*σ t*σ t-μu t*(bW*σ t))/(σ t)^2
    field_simp [hσT.ne']
  have hb : HasDerivAt b (bUW-2*b t*bW) t := by
    convert hvu.div (hv.const_mul 2) (mul_ne_zero (by norm_num) hV.ne') using 1
    change bUW-2*(vu t/(2*v t))*bW =
      (2*bUW*v t*(2*v t)-vu t*(2*(2*bW*v t)))/(2*v t)^2
    field_simp [hV.ne']
  have hg : HasDerivAt g (-aW-bW*g t) t := by
    convert (HasDerivAt.const_sub x hμ₁).div hσ hσT.ne' using 1
    change -aW-bW*((x-μ t)/σ t) =
      (-(aW*σ t)*σ t-(x-μ t)*(bW*σ t))/(σ t)^2
    field_simp [hσT.ne']
  have hScore := (ha.mul hg).add (hb.mul ((hg.pow 2).sub_const 1))
  convert hP'.mul hScore using 1
  simp only [Pi.add_apply,Pi.mul_apply,Pi.pow_apply]
  norm_num
  ring

end DufetelleMath.MathematicalFinance
