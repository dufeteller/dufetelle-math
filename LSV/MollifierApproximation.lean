/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.MeasureTheory.NonnegativeL1Convergence
import LSV.WeightedProducts
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Foundations.Analysis.PlanarMollifier

open MeasureTheory Filter Set ContinuousLinearMap
open scoped Topology Convolution ContDiff
namespace LSV
noncomputable section

local instance : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure :=
  Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure ℝ)

end
end LSV
