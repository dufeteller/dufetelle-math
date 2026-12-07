import LSV.RelativeCompletedFiltration

/-! A direct historical import must allow the named measurable-space argument. -/

open MeasureTheory ProbabilityTheory Set

section

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

#check (LSV.FiniteHorizonBrownian.relativeCompleted (mΩ := mΩ))

end
