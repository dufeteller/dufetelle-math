import LSV.WeakScalarComposition
import Foundations.Analysis.WeakSquareProduct

open MeasureTheory Filter Set
open scoped Topology ContDiff
namespace LSV
noncomputable section

-- Keep the historical continuous scalar action in these public signatures.
attribute [local instance 2000] IsModuleTopology.toContinuousSMul

theorem squareCut_hasDerivAt (ε : ℝ) (hε : 0 < ε) (s : ℝ) :
    HasDerivAt (squareCut ε) (squareCutDeriv ε s) s :=
  hasDerivAt_squareCut ε hε s

end
end LSV
