/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.WeakSquareProduct
import LSV.WeakDominatedTransfer
import Foundations.Analysis.WeakTruncation

open MeasureTheory Filter Set
open scoped Topology
namespace LSV
noncomputable section

-- Keep the historical continuous scalar action in these public signatures.
attribute [local instance 2000] IsModuleTopology.toContinuousSMul

theorem weakCut_hasDerivAt (ε : ℝ) (hε : 0 < ε) (s : ℝ) :
    HasDerivAt (weakCut ε) (weakCutDeriv ε s) s :=
  hasDerivAt_weakCut ε hε s

end
end LSV
