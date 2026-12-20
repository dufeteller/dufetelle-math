import LSV.LocalizedGlobalItoIntegral
import LSV.LocalizedItoScalarMultiplication

/-! Multiplying genuine bracket-energy integrals by a constant. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace LSV.OriginalLSVCoefficientValues

variable {d : OriginalLSVCoefficientValues} {hT : 0 ≤ d.T}
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω)}
variable {W : Icc (0 : ℝ) d.T → Ω → ℝ} {θ F : ℝ → Ω → ℝ}
variable {J : Icc (0 : ℝ) d.T → Ω → ℝ}

/-- Scaling the actual elementary sums preserves their random bracket-energy limit. -/
theorem IsUniformGridBracketDensityItoIntegral.const_mul
    (hJ : d.IsUniformGridBracketDensityItoIntegral hT μ ℱ W θ F J) (c : ℝ) :
    d.IsUniformGridBracketDensityItoIntegral hT μ ℱ W θ
      (fun s w => c*F s w) (fun t w => c*J t w) := by
  obtain ⟨H,C,hC,hHa,hHb,hHe,hHl⟩ := hJ.approximation
  obtain ⟨CF,hF⟩ := hJ.integrand_bounded
  refine ⟨measurable_const.mul hJ.integrand_measurable,
    ⟨|c| * CF,fun s w => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hF s w) (abs_nonneg _)⟩,
    fun t => (hJ.integral_memLp t).const_mul c,?_⟩
  refine ⟨fun n k w => c*H n k w,fun n => |c| * C n,
    fun n => mul_nonneg (abs_nonneg _) (hC n),fun n k => stronglyMeasurable_const.mul (hHa n k),
    fun n k w => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hHb n k w) (abs_nonneg _),?_,?_⟩
  · simpa only [uniformStepField,← mul_sub,mul_pow,mul_assoc,integral_const_mul,mul_zero]
      using hHe.const_mul (c^2)
  · intro t
    have hS (n : ℕ) (w : Ω) : elementaryMartingaleProcess W (d.scalarNormalizationGrid hT n)
        (fun k w => c*H n k w) (n+1) t w =
        c*elementaryMartingaleProcess W (d.scalarNormalizationGrid hT n) (H n) (n+1) t w := by
      simp only [elementaryMartingaleProcess,elementaryMartingaleSegment,mul_assoc,Finset.mul_sum]
    simpa only [hS,← mul_sub,mul_pow,integral_const_mul,mul_zero] using (hHl t).const_mul (c^2)

/-- The scalar multiplication law persists after square-energy completion. -/
theorem IsFiniteBracketEnergyItoIntegral.const_mul
    (hJ : d.IsFiniteBracketEnergyItoIntegral hT μ ℱ W θ F J) (c : ℝ) :
    d.IsFiniteBracketEnergyItoIntegral hT μ ℱ W θ (fun s w => c*F s w) (fun t w => c*J t w) := by
  obtain ⟨Fn,Jn,hJn,hJa,hFe,hJe⟩ := hJ.approximation
  refine ⟨measurable_const.mul hJ.integrand_measurable,hJ.integrand_memLp.const_mul c,
    fun t => (hJ.integral_memLp t).const_mul c,
    fun n s w => c*Fn n s w,fun n t w => c*Jn n t w,
    fun n => (hJn n).const_mul c,fun n t => stronglyMeasurable_const.mul (hJa n t),?_,?_⟩
  · simpa only [← mul_sub,mul_pow,integral_const_mul,mul_zero] using hFe.const_mul (c^2)
  · intro t
    simpa only [← mul_sub,mul_pow,integral_const_mul,mul_zero] using (hJe t).const_mul (c^2)

/-- Scaling a continuous local integral uses the same exhausting stops and
scales every stopped quadratic compensator by the square of the constant. -/
theorem IsContinuousLocalUnitClockItoIntegral.const_mul {I : Ω → C(Icc (0 : ℝ) d.T,ℝ)}
    (hI : d.IsContinuousLocalUnitClockItoIntegral hT μ ℱ W F I) (c : ℝ) :
    d.IsContinuousLocalUnitClockItoIntegral hT μ ℱ W (fun s w => c*F s w) (fun w => c • I w) := by
  obtain ⟨σ,hσ,hMon,hExh,hStops⟩ := hI
  refine ⟨σ,hσ,hMon,hExh,⟨hStops.measurable_integral.const_smul c,?_,?_,?_,?_⟩⟩
  · intro t
    exact stronglyMeasurable_const.mul (hStops.integral_adapted t)
  · intro n
    exact (hStops.integral_martingale n).smul c
  · intro n
    exact (hStops.integral_property n).const_mul c
  · intro n
    have h := (hStops.integral_compensator n).smul (c^2)
    have he (t : Icc (0 : ℝ) d.T) (w : Ω) :
        ((c • I w) (min t (σ n w)))^2-
          (∫ s in Ioc 0 t.val,(c*F s w)^2*d.stoppedBracketDensity (fun _ _ => 1) (σ n) s w) =
        c^2*((I w (min t (σ n w)))^2-
          (∫ s in Ioc 0 t.val,(F s w)^2*d.stoppedBracketDensity (fun _ _ => 1) (σ n) s w)) := by
      simp only [ContinuousMap.smul_apply,smul_eq_mul,mul_pow,mul_assoc,integral_const_mul,mul_sub]
    convert h using 1
    funext t w
    exact he t w

end LSV.OriginalLSVCoefficientValues
