import DufetelleMath.MathematicalFinance.CIRStationaryCenteredEnergy
import Foundations.Analysis.WeakBoundaryIntegration

/-! Return the CIR vertical weak current to the interior generator at the degenerate edge. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Interval Topology

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Probability

/-- The equilibrium vertical current has the weak CIR generator identity on
an interval reaching the zero-factor edge. The test gradient can be nonzero
at zero; the factor diffusion flux supplies the vanishing boundary trace. -/
theorem integral_cirVerticalGenerator_eq_flux {ν rate T ξ : ℝ} (hν : 0 < ν) (hr : 0 < rate)
    (hT : 0 < T) {f fy g gy : ℝ → ℝ} (hf : Measurable f) (hfy : Measurable fy)
    (hD : ∀ y ∈ Ioc 0 T, HasDerivAt f (fy y) y)
    (hEnergy : IntegrableOn (fun y => gammaPDFReal ν rate y*(f y)^2) (Ioo 0 T))
    (hGrad : IntegrableOn (fun y => gammaPDFReal ν rate y*(y*(fy y)^2)) (Ioo 0 T))
    (hg : Continuous g) (hgD : ∀ y ∈ Ioc 0 T, HasDerivAt g (gy y) y) (hgT : g T = 0)
    (hfirst : IntegrableOn (fun y => gammaPDFReal ν rate y*f y*((ν-rate*y)*g y+y*gy y)) (Ioo 0 T))
    (hsecond : IntegrableOn (fun y => y*gammaPDFReal ν rate y*fy y*g y) (Ioo 0 T)) :
    (∫ y in Ioo 0 T, gammaPDFReal ν rate y*f y*((ξ^2/2)*((ν-rate*y)*g y+y*gy y))) =
      -(∫ y in Ioo 0 T, (ξ^2/2)*y*gammaPDFReal ν rate y*fy y*g y) := by
  let π := gammaPDFReal ν rate
  let F (y : ℝ) := y*π y*f y*g y
  let P (y : ℝ) := π y*f y*((ν-rate*y)*g y+y*gy y)
  let Q (y : ℝ) := y*π y*fy y*g y
  have hlimFlux := tendsto_zero_cir_diffusion_flux_of_energy hν hr hT hf hfy hD hEnergy hGrad
  have hlimF : Tendsto F (𝓝[>] 0) (𝓝 0) := by
    simpa only [F,zero_mul] using hlimFlux.mul (hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  have hD' (y : ℝ) (hy : y ∈ Ioc 0 T) : HasDerivAt F (P y+Q y) y := by
    have hd := ((hasDerivAt_mul_gammaPDFReal_interior ν rate y hy.1).fun_mul (hD y hy)).fun_mul (hgD y hy)
    exact hd.congr_deriv (by dsimp only [π,P,Q]; ring)
  have hInt : IntegrableOn (P+Q) (Ioo 0 T) := hfirst.add hsecond
  have hFund := DufetelleMath.Analysis.integral_Ioo_derivative_eq_of_right_limit hT hlimF hD' hInt
  rw [show F T = 0 from by simp [F,hgT],sub_zero] at hFund
  change (∫ y in Ioo 0 T, P y+Q y) = 0 at hFund
  rw [integral_add hfirst hsecond] at hFund
  have h1 : (∫ y in Ioo 0 T, π y*f y*((ξ^2/2)*((ν-rate*y)*g y+y*gy y))) =
      (ξ^2/2)*(∫ y in Ioo 0 T, P y) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all _ fun y => by dsimp only [P]; ring
  have h2 : (∫ y in Ioo 0 T, (ξ^2/2)*y*π y*fy y*g y) =
      (ξ^2/2)*(∫ y in Ioo 0 T, Q y) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all _ fun y => by dsimp only [Q]; ring
  rw [h1,h2,← mul_neg]
  exact congrArg ((ξ^2/2)*·) (eq_neg_of_add_eq_zero_left hFund)

end DufetelleMath.MathematicalFinance
