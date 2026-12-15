import DufetelleMath.MathematicalFinance.ComplexVolatilityGaussian
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Complex conditional variance bounds uniform over a piecewise-constant
volatility calendar. -/

open Complex Finset
open scoped BigOperators

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

/-- The nonnegative integrated factor weights preserve the real part
floor of the complex Gaussian variance across the entire calendar. The
norm of the complex variance has the matching upper bound. -/
theorem complexVolatility_aggregate_variance_bounds {ι : Type*} (I : Finset ι)
    (a : ι → ℂ) (V : ι → ℝ) {R : ℝ} (hR : R < 1/2)
    (ha : ∀ i ∈ I, ‖a i-1‖ ≤ R) (hV : ∀ i ∈ I, 0 ≤ V i) :
    (1-2*R)*(∑ i ∈ I, V i) ≤ (∑ i ∈ I, (V i:ℂ)*(a i)^2).re ∧
      ‖∑ i ∈ I, (V i:ℂ)*(a i)^2‖ ≤ (1+R)^2*(∑ i ∈ I, V i) := by
  constructor
  · change _ ≤ Complex.reCLM (∑ i ∈ I, (V i:ℂ)*(a i)^2)
    rw [mul_sum,map_sum Complex.reCLM]
    apply sum_le_sum
    intro i hi
    simp only [Complex.reCLM_apply,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    rw [mul_comm (V i)]
    exact mul_le_mul_of_nonneg_right (complexVolatility_sq_re_lower hR (ha i hi)) (hV i hi)
  · rw [mul_sum]
    refine (norm_sum_le I _).trans (sum_le_sum fun i hi => ?_)
    have hNorm : ‖a i‖ ≤ 1+R := by
      calc
        ‖a i‖ = ‖a i-1+1‖ := by rw [sub_add_cancel]
        _ ≤ ‖a i-1‖+‖(1:ℂ)‖ := norm_add_le _ _
        _ ≤ 1+R := by rw [norm_one,add_comm ‖a i-1‖ 1]; exact add_le_add_right (ha i hi) 1
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (hV i hi),norm_pow,mul_comm (V i)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hNorm 2) (hV i hi)

/-- The imaginary mean contribution from the variance drift on a
calendar is no larger than (R(1+R)) times the integrated factor. -/
theorem complexVolatility_aggregate_mean_drift_im_bound {ι : Type*} (I : Finset ι)
    (a : ι → ℂ) (V : ι → ℝ) {R : ℝ} (hR₀ : 0 ≤ R)
    (ha : ∀ i ∈ I, ‖a i-1‖ ≤ R) (hV : ∀ i ∈ I, 0 ≤ V i) :
    |(∑ i ∈ I, (a i)^2*(V i/2:ℝ)).im| ≤ R*(1+R)*(∑ i ∈ I, V i) := by
  have he : (∑ i ∈ I, (a i)^2*(V i/2:ℝ)).im =
      ∑ i ∈ I, (a i).im*(a i).re*V i := by
    change Complex.imCLM (∑ i ∈ I, (a i)^2*(V i/2:ℝ)) = _
    rw [map_sum]
    apply sum_congr rfl
    intro i _
    simp only [Complex.imCLM_apply,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      mul_zero,zero_add,pow_two]
    ring
  rw [he,mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  apply sum_le_sum
  intro i hi
  have hIm : |(a i).im| ≤ R := by
    simpa only [Complex.sub_im,Complex.one_im,sub_zero] using
      (Complex.abs_im_le_norm (a i-1)).trans (ha i hi)
  have hRe : |(a i).re| ≤ 1+R := by
    have hh : |(a i).re-1| ≤ R := by
      simpa only [Complex.sub_re,Complex.one_re] using
        (Complex.abs_re_le_norm (a i-1)).trans (ha i hi)
    refine abs_le.mpr ⟨?_,?_⟩ <;> linarith only [(abs_le.mp hh).1,(abs_le.mp hh).2]
  rw [abs_mul,abs_mul,abs_of_nonneg (hV i hi)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul hIm hRe (abs_nonneg _) hR₀) (hV i hi)

end DufetelleMath.MathematicalFinance
