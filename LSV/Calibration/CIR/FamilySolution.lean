/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.FamilyEnergy
import LSV.Calibration.CIR.CurveWeakSolution

/-!
# Realization of the limiting joint equation by calibrated CIR paths
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5.Parabolic (Field)
open LSV.Interval (Cylinder Model PriceDensity Strong)
namespace Regularization
open Quadratic (Construction)
variable {D : Market} {P : Parameters} {μ : ProbabilityMeasure (ℝ × ℝ)} {m : ℕ}
  {p K : ℝ} {k : ℝ≥0}

namespace Family
variable {reg : Regime} (F : Family D P μ m reg) {n : ℕ} {t x δ R : ℝ}

namespace Narrow
variable {F} (L : F.Narrow) {s : ℝ}
open scoped ContDiff

open LSV.Interval (point measurable_point)
open Sequence.Limit.WeakSolution (secondBudget)
namespace Joint
variable {L} (H : L.Joint)

variable (hi : Integrable (fun z => reg.moment z.2) (μ : Measure (ℝ × ℝ)))

variable (q : PriceDensity D.T ((D.target P).prices μ))


def reference (D : Market) (P : Parameters) (μ : ProbabilityMeasure (ℝ × ℝ))
    (q : PriceDensity D.T ((D.target P).prices μ)) : Reference D P μ :=
  ⟨Classical.choose ((D.target P).coupling μ),
    Classical.choose_spec ((D.target P).coupling μ),q⟩

def curve : (reference D P μ q).Curve where
  ν := L.law
  p := H.p
  continuous := L.continuous.continuousOn
  start := L.start
  lives := L.lives
  price := fun _ ht => L.projected ht
  measurable := H.measurable
  nonnegative := H.nonnegative
  density := H.density.1
  weighted_density := (H.weighted_density hi).1
  marginal_eq := H.marginal_eq q
  slices := H.slices

theorem balanced : (H.curve hi q).Balanced := fun g _ ht => H.equation hi g ht

theorem weak_solution (hx : Integrable (fun z => exp z.1) (μ : Measure (ℝ × ℝ))) :
    ∃ Q, (H.curve hi q).WeakSolution Q :=
  (H.curve hi q).weak_solution (H.balanced hi q) hx
end Joint

end Narrow

end Family

end Regularization

end
end LSV.Calibration.CIR
