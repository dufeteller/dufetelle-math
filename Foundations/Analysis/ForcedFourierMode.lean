import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-! The zero-trace Duhamel solution for one forced Fourier mode. -/

open MeasureTheory Set intervalIntegral

namespace DufetelleMath.Analysis

/-- Zero-trace solution of one complex mode with a locally integrable source.
The real part of the exponent may vanish, so the zero mode uses the same formula. -/
noncomputable def forcedFourierMode (rate : ℂ) (f : ℝ → ℂ) (t : ℝ) : ℂ :=
  ∫ s in 0..t, Complex.exp (rate * ((t : ℂ) - (s : ℂ))) * f s

private theorem forcedFourierMode_eq_primitive (rate : ℂ) (f : ℝ → ℂ) (t : ℝ) :
    forcedFourierMode rate f t = Complex.exp (rate * (t : ℂ)) *
      ∫ s in 0..t, Complex.exp (-rate * (s : ℂ)) * f s := by
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro s _
  change Complex.exp (rate * ((t : ℂ) - (s : ℂ))) * f s =
    Complex.exp (rate * (t : ℂ)) * (Complex.exp (-rate * (s : ℂ)) * f s)
  have he : rate * ((t : ℂ) - (s : ℂ)) = rate * (t : ℂ) + (-rate) * (s : ℂ) := by ring
  rw [he, Complex.exp_add, mul_assoc]

/-- The Duhamel convolution has the prescribed trace and solves the mode
equation almost everywhere for an interval-integrable source. -/
theorem forcedFourierMode_evolution (rate : ℂ) (f : ℝ → ℂ) {T : ℝ} (hT : 0 ≤ T)
    (hf : IntervalIntegrable f volume 0 T) :
    forcedFourierMode rate f 0 = 0 ∧ ContinuousOn (forcedFourierMode rate f) (Icc 0 T) ∧
      ∀ᵐ t ∂volume.restrict (Ioc 0 T),
        HasDerivAt (forcedFourierMode rate f) (rate * forcedFourierMode rate f t + f t) t := by
  let e (t : ℝ) := Complex.exp (rate * (t : ℂ))
  let g (t : ℝ) := Complex.exp (-rate * (t : ℂ)) * f t
  let G (t : ℝ) := ∫ s in 0..t, g s
  have he : Continuous e := Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  have hg : IntervalIntegrable g volume 0 T :=
    hf.continuousOn_mul ((Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)).continuousOn)
  have hG : ContinuousOn G (Icc 0 T) := by
    simpa only [uIcc_of_le hT] using continuousOn_primitive_interval' hg left_mem_uIcc
  have eq (t : ℝ) : forcedFourierMode rate f t = e t * G t :=
    forcedFourierMode_eq_primitive rate f t
  refine ⟨by simp [forcedFourierMode], (he.continuousOn.mul hG).congr (fun t _ => eq t), ?_⟩
  filter_upwards [ae_restrict_of_ae (s := Ioc 0 T) hg.ae_hasDerivAt_integral,
    ae_restrict_mem measurableSet_Ioc] with t ht ht'
  have hu : t ∈ uIcc 0 T := by rw [uIcc_of_le hT]; exact ⟨ht'.1.le, ht'.2⟩
  have hdt : HasDerivAt G (g t) t := ht hu 0 left_mem_uIcc
  have hcoe : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 t := by
    simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one] using!
      (Complex.ofRealCLM.hasDerivAt (x := t))
  have hge : HasDerivAt e (e t * rate) t := by
    simpa only [mul_one] using (hcoe.const_mul rate).cexp
  have hr := hge.mul hdt
  have heq : e t * g t = f t := by
    change Complex.exp (rate * (t : ℂ)) * (Complex.exp (-rate * (t : ℂ)) * f t) = f t
    rw [← mul_assoc, ← Complex.exp_add, neg_mul, add_neg_cancel, Complex.exp_zero, one_mul]
  have hv : e t * rate * G t + e t * g t = rate * forcedFourierMode rate f t + f t := by
    rw [heq, eq]
    ring
  rw [← hv]
  exact hr.congr_of_eventuallyEq (Filter.Eventually.of_forall eq)

end DufetelleMath.Analysis
