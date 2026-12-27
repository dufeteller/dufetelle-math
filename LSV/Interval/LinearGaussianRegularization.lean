/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.LinearOccupation
import LSV.SpatialGaussianCovarianceSmoothing

/-! Adapted from LSV.Classical.WholeSpaceGaussianRegularization for a normalized linear curve. -/

open MeasureTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
namespace LSV
noncomputable section
namespace Interval.LinearCurve
variable {T : ℝ} {hT : 0 < T}
    {μ₀ : ProbabilityMeasure (ℝ×ℝ)} (C : LinearCurve hT μ₀)

def gaussianDensity (ε : ℝ) (w : ℝ×(ℝ×ℝ)) : ℝ :=
  spatialGaussianLawDensity (C.law w.1) ε w.2

def gaussianCoefficient (ε : ℝ) (f : ℝ×(ℝ×ℝ)→ℝ) (w : ℝ×(ℝ×ℝ)) : ℝ :=
  spatialGaussianConditionalWeight (C.law w.1) ε (fun y=>f (w.1,y)) w.2

theorem gaussianDensity_positive (ε : ℝ) (hε : 0<ε) (w : ℝ×(ℝ×ℝ)) :
    0<C.gaussianDensity ε w:=spatialGaussianLawDensity_positive (C.law w.1) ε hε w.2

theorem gaussianDensity_measurable (ε : ℝ) : Measurable (C.gaussianDensity ε) :=
  spatialGaussianLawWeight_joint_measurable C.law C.continuous ε (fun _=>1) measurable_const

theorem gaussianDensity_integrable_mass (ε : ℝ) (hε : 0<ε) (t : ℝ) :
    Integrable (fun z=>C.gaussianDensity ε (t,z)) volume ∧
      (∫ z,C.gaussianDensity ε (t,z) ∂volume)=1:=
  spatialGaussianLawDensity_integrable_mass (C.law t) ε hε

theorem gaussianCoefficient_measurable (ε : ℝ) (f : ℝ×(ℝ×ℝ)→ℝ) (hf : Measurable f) :
    Measurable (C.gaussianCoefficient ε f) :=
  (spatialGaussianLawWeight_joint_measurable C.law C.continuous ε f hf).div
    (C.gaussianDensity_measurable ε)

theorem gaussianCoefficient_flux (ε : ℝ) (hε : 0<ε) (f : ℝ×(ℝ×ℝ)→ℝ)
    (w : ℝ×(ℝ×ℝ)) :
    C.gaussianDensity ε w*C.gaussianCoefficient ε f w=
      spatialGaussianLawWeight (C.law w.1) ε (fun y=>f (w.1,y)) w.2 :=
  spatialGaussianConditionalWeight_flux (C.law w.1) ε hε _ w.2

end Interval.LinearCurve
end
end LSV
