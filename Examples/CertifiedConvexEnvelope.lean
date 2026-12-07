import Foundations.Optimization.ConvexEnvelope

/-! A tolerance check whose largest gap occurs strictly inside the segment. -/

namespace DufetelleMath.Examples.CertifiedConvexEnvelope

open DufetelleMath.Optimization.ConvexEnvelope

private def crossingSegment : SegmentCertificate where
  left := 0
  right := 1
  upperLeft := 1
  upperRight := 1
  lowerLeft := ⟨1, 0⟩
  lowerRight := ⟨-1, 1⟩

theorem crossing_width_accepted : crossingSegment.verifyWidth (1 / 2) = true := by
  decide +kernel

example : crossingSegment.verifyWidth (1 / 4) = false := by decide +kernel

example : ({ crossingSegment with right := 0 } : SegmentCertificate).verifyWidth 1 = false := by
  decide +kernel

private def parallelSegment : SegmentCertificate :=
  { crossingSegment with lowerRight := ⟨1, -1⟩ }

example : parallelSegment.verifyWidth 1 = true := by decide +kernel

end DufetelleMath.Examples.CertifiedConvexEnvelope
