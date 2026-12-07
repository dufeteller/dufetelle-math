import Foundations.Optimization.AdaptiveConvexEnvelope
import Foundations.Optimization.ConvexEnvelopeTable

/-! Regression checks for exact subdivision and rational coupon lookup. -/

namespace DufetelleMath.Examples.ConvexEnvelopeChecks

open Optimization Optimization.ConvexEnvelope

private def exactNode (t : ℚ) : NodeBound := ⟨t, ⟨1, 0⟩⟩

private def impreciseNode (t : ℚ) : NodeBound := ⟨t + 1, ⟨1, 0⟩⟩

example : (adaptiveSegments exactNode 0 0 0 1).isSome = true := by
  decide +kernel

example : (adaptiveSegments impreciseNode (1 / 2) 2 0 1).isNone = true := by
  decide +kernel

private def table : Table 0 where
  grid := ⟨![0, 1], by decide +kernel, by decide +kernel⟩
  upper := ![0, 1]
  lower := fun _ => ⟨1, 0⟩

example : table.verifyWidth 0 = true := by decide +kernel
example : table.verifyWidth (-1 / 10) = false := by decide +kernel
example : table.mark (1 / 2) = some (1 / 2) := by decide +kernel
example : table.mark 2 = none := by decide +kernel

end DufetelleMath.Examples.ConvexEnvelopeChecks
