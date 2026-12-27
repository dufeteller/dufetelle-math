/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.FactorFirstBudget
import LSV.Calibration.CIR.QuadraticPotential
import LSV.Calibration.CIR.PlainBarrier

/-!
# Confinement for regularized CIR targets with one or two initial moments
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section


/-- The quadratic regime is the one used in the French dynamic theorem.
In the linear regime the initial law determines a smooth superlinear potential. -/
inductive Regime where
  | quadratic
  | linear (S : Plain.Scales)

namespace Regime
variable (reg : Regime)

def potential : Potential := match reg with
  | .quadratic => Quadratic.potential
  | .linear S => S.potential

def moment (y : ℝ) : ℝ := match reg with
  | .quadratic => y^2
  | .linear _ => y

theorem measurable : Measurable reg.moment := by
  cases reg <;> unfold moment <;> simp only <;> fun_prop

theorem nonnegative {y : ℝ} (hy : 0 ≤ y) : 0 ≤ reg.moment y := by
  cases reg <;> simp [moment,hy]

theorem dominates (y : ℝ) : y ≤ 1 + reg.moment y := by
  cases reg <;> simp only [moment] <;> nlinarith [sq_nonneg (y-1)]

open Sequence.Limit.WeakSolution (firstBudget secondBudget)

def bound (P : Parameters) (μ : ProbabilityMeasure (ℝ × ℝ)) := match reg with
  | .quadratic => secondBudget P μ
  | .linear _ => firstBudget P μ

end Regime

end
end LSV.Calibration.CIR
