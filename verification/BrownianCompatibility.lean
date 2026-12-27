/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.RelativeCompletedFiltration

/-! A direct historical import must allow the named measurable-space argument. -/

open MeasureTheory ProbabilityTheory Set

section

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

#check (LSV.FiniteHorizonBrownian.relativeCompleted (mΩ := mΩ))

end
