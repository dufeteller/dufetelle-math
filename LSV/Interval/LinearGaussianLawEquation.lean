/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.LinearGaussianProbabilityCurve
import LSV.Interval.LinearGaussianFokkerPlanck

/-! Adapted from LSV.Classical.WholeSpaceGaussianLawEquation for a normalized linear curve. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace LSV
noncomputable section
namespace Interval.LinearCurve
variable {T : ℝ} {hT : 0 < T}
    {μ₀ : ProbabilityMeasure (ℝ×ℝ)} (C : LinearCurve hT μ₀)

/-- Integration against the explicitly constructed regularised probability
uses its actual smoothed density. This is the total Bochner integral identity,
so no additional integrability premise is imposed. -/
theorem timeGaussianLaw_integral (ε : ℝ) (hε : 0<ε) (t : ℝ) (ht : 0≤t)
    (f : ℝ×ℝ→ℝ) :
    (∫z,f z ∂(C.timeGaussianLaw ε t : Measure (ℝ×ℝ)))=
      ∫z,C.timeGaussianDensity ε (t,z)*f z := by
  rw [C.timeGaussianLaw_density ε hε t ht]
  exact integral_withDensity_ofReal volume (fun z=>C.timeGaussianDensity ε (t,z))
    ((C.timeGaussianDensity_measurable ε).comp
      (measurable_const.prodMk measurable_id)).aemeasurable
    (ae_of_all _ (fun z=>(C.timeGaussianDensity_positive ε hε (t,z) ht).le)) f

/-- The same continuous Gaussian-smoothed laws solve the actual linear
Fokker--Planck equation, with the heat covariance and the correct initial
convolution. No probability law on trajectories is supplied or assumed. -/
theorem timeGaussianLaw_generator_equation (H : C.Equation)
    (R : ℝ) (hR : R∈Icc 0 T) (ε : ℝ) (hε : 0<ε)
    (φ : ℝ×ℝ→ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    (∫z,φ z ∂(C.timeGaussianLaw ε R : Measure (ℝ×ℝ)))=
      (∫z,φ z ∂(C.timeGaussianLaw ε 0 : Measure (ℝ×ℝ)))+
      ∫s in 0..R,∫z,C.timeGaussianGenerator ε φ (s,z)
        ∂(C.timeGaussianLaw ε s : Measure (ℝ×ℝ)) := by
  have hh:=C.timeGaussianDensity_generator_equation H R hR ε hε φ hφ hc
  have hinit (z : ℝ×ℝ) : C.timeGaussianDensity ε (0,z)=spatialGaussianLawDensity μ₀ ε z:=by
    simp only [timeGaussianDensity,gaussianDensity,C.initial,add_zero,mul_one]
  have he : (∫s in 0..R,∫z,C.timeGaussianGenerator ε φ (s,z)
        ∂(C.timeGaussianLaw ε s : Measure (ℝ×ℝ)))=
      ∫s in 0..R,∫z,C.timeGaussianDensity ε (s,z)*C.timeGaussianGenerator ε φ (s,z) := by
    apply intervalIntegral.integral_congr_uIoo
    intro s hs
    rw [uIoo_of_le hR.1] at hs
    exact C.timeGaussianLaw_integral ε hε s hs.1.le _
  rw [C.timeGaussianLaw_integral ε hε R hR.1 φ,
    C.timeGaussianLaw_integral ε hε 0 le_rfl φ,he]
  simp_rw [hinit]
  simpa only [mul_comm] using hh

end Interval.LinearCurve
end
end LSV
