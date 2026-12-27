/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.StrongSolution
import LSV.StrongExistence.SpecifiedPriceComparison

/-!
# Prescribing the Brownian driver of the autonomous factor first
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 1900000
namespace LSV.Calibration.V5
noncomputable section

variable {d : Data} {P : Potential d} {D : Directions d} {ι : Type} [Fintype ι]

open LSV.Interval (Point Cylinder integral_version martingale_completed)
open ProbabilityTheory LSV.Interval.Clock
open LSV.Interval (cylinderPoint measurable_cylinderPoint pathHorizon)
open scoped ContDiff
variable {B : Bounds P D} {μ : ProbabilityMeasure (ℝ × ℝ)} {A : Target d}
  {Q : ℝ → ProbabilityMeasure ℝ} {S : Solution A B μ Q}


open OriginalLSVCoefficientValues
namespace FactorDrivers
variable
  {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
  {ℱ : Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω)}
  {X Y W : Ω → Paths d.T}


def independent (d : Data) : Data :=
  { d with rho := fun _ => 0, mrho := measurable_const,
           correlation := fun _ _ _ _ _ => by norm_num }

def coefficients (S : Solution A B μ Q) : FactorFirstCoefficients where
  priceB z := d.cash S.p z * d.factorRho z
  priceU z := d.cash S.p z * √(1-d.factorRho z^2)
  factorDrift := d.atZeroPrice d.b
  factorDiffusion := d.atZeroPrice d.eta
  priceB_measurable := (d.cash_measurable S.equation.measurable).mul d.factorRho_measurable
  priceU_measurable := (d.cash_measurable S.equation.measurable).mul
    ((measurable_const.sub (d.factorRho_measurable.pow_const 2)).sqrt)
  factorDrift_measurable := d.atZeroPrice_measurable d.mb
  factorDiffusion_measurable := d.atZeroPrice_measurable d.meta'

def logRow (S : Solution A B μ Q) : TwoDriverScalarCoefficients where
  drift z := -d.variance S.p z/2
  diffusion₁ z := √(d.variance S.p z)*d.factorRho z
  diffusion₂ z := √(d.variance S.p z)*√(1-d.factorRho z^2)
  drift_measurable := ((d.measurable_effective S.equation.measurable).comp
    measurable_cylinderPoint).neg.div_const _
  diffusion₁_measurable := ((d.measurable_effective S.equation.measurable).comp
    measurable_cylinderPoint).sqrt.mul d.factorRho_measurable
  diffusion₂_measurable := ((d.measurable_effective S.equation.measurable).comp
    measurable_cylinderPoint).sqrt.mul
      ((measurable_const.sub (d.factorRho_measurable.pow_const 2)).sqrt)

def Driven (S : Solution A B μ Q) (ν : Measure Ω)
    (ℱ : Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (X W : Ω → Paths d.T) : Prop :=
  (pathHorizon d.T).HasSpecifiedFactorFirstEquations d.T_pos.le (coefficients S) ν ℱ X
    (fun t o => (W o t).1) (fun t o => (W o t).2)

def LogEquation (S : Solution A B μ Q) (ν : Measure Ω)
    (ℱ : Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (X W : Ω → Paths d.T) : Prop :=
  (pathHorizon d.T).HasTwoDriverCoordinate d.T_pos.le (logRow S) Prod.fst ν ℱ X
    (fun t o => (W o t).1) (fun t o => (W o t).2)

structure Source (S : Solution A B μ Q) (U : Paths d.T → Paths d.T) : Prop where
  pair : BrownianPair d S.law.toMeasure (natural d S.law) U
  price : LogEquation S S.law.toMeasure (natural d S.law) id U
  driven : Driven S S.law.toMeasure (natural d S.law) id U

end FactorDrivers


end
end LSV.Calibration.V5
