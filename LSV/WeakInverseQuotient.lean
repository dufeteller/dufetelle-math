/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.WeakProductRule
import Foundations.Analysis.WeakInverseQuotient

open MeasureTheory Filter Set
open scoped Topology ContDiff
namespace LSV
noncomputable section

-- Keep the historical continuous scalar action in these public signatures.
attribute [local instance 2000] IsModuleTopology.toContinuousSMul

theorem shiftedInverse_hasDerivAt (c : ℝ) (hc : 0 < c) (s : ℝ) (hs : 0 ≤ s) :
    HasDerivAt (shiftedInverse c) (shiftedInverseDeriv c s) s :=
  hasDerivAt_shiftedInverse c hc s hs

end
end LSV
