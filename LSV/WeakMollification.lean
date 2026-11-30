import LSV.MollifierApproximation
import LSV.SmoothWeakDerivative
import Foundations.Analysis.PlanarWeakMollification

open MeasureTheory Set ContinuousLinearMap
open scoped Topology Convolution ContDiff
namespace LSV
noncomputable section

local instance : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure :=
  Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure ℝ)

end
end LSV
