/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.CurvePlainCuts

/-!
# Theorem 2(i) and the strong implication of (1.4)
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5 (tests penalty penalty_pos)
variable {D : Market} {P : Parameters} {μ : ProbabilityMeasure (ℝ × ℝ)}

namespace Reference
variable (F : Reference D P μ)

open LSV.Interval (Cylinder Model)

open LSV.Interval (Strong point measurable_point)

namespace Curve
variable {F} (L : F.Curve)

variable {i : Axis} {m : Mode} {G : Cylinder → ℝ} {r R : ℝ}

open Physical
variable {z : ℝ × ℝ}

variable {L} {S : Strip D} {a : ℝ → ℝ} {t x u : ℝ}

variable {c : Convention D} {K : ℝ≥0} {W : ℝ × ℝ → ℝ} {B : ℝ}


open LSV.Interval.Clock
variable {Q : ProbabilityMeasure (Paths D.T)}

theorem WeakSolution.of_small_cuts.{u} (hs : L.WeakSolution Q) (hr : D.Spatial K)
    (hc : ∀ S : Strip D, L.SmallCuts S) (c : Convention D) :
    Unique.{u} L Q c ∧ StronglyRealizable.{u} L Q c :=
  ⟨approximation_unique hs fun S => (hc S).approximation hr c,
    approximation_strong hs fun S => (hc S).approximation hr c⟩

theorem WeakSolution.strong_plain.{u} (hs : L.WeakSolution Q) (hr : D.Spatial K)
    (he : StripEnergy D P F.q.q L.p .plain) (c : Convention D) :
    Unique.{u} L Q c ∧ StronglyRealizable.{u} L Q c :=
  hs.of_small_cuts hr (L.plain_cuts he) c

end Curve
end Reference


end
end LSV.Calibration.CIR
