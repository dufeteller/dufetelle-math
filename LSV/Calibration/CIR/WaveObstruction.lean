/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.WaveBackground
import LSV.Calibration.CIR.WaveBlowup

/-!
# A uniformly spatially regular variance with no locally finite time derivative of its price density
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5 (Elliptic PriceEquation SliceLaw)
open V5.Parabolic (Field Pt)
open scoped ContDiff
namespace Wave
variable {x y t s a b c r u : ℝ} {f g : Field}


namespace Frequency
variable (F : Frequency)

theorem no_order (ha : 0 < a) : ¬ OrderZero (density F.mass a) :=
  fun h => F.unbounded (order_perturbation F.mass_cont ha h)

theorem no_measure (ha : 0 < a) : ¬ MeasureDerivative (density F.mass a) :=
  fun h => F.no_order ha (measure_order h)

end Frequency

/-- Proposition 2. The Gaussian initial law and all later densities satisfy
the compact-test equation. Even the order-zero estimate on one fixed compact
subset of the open time strip fails. -/
theorem proposition_two (hs : s ∈ Ico (0:ℝ) 1) :
    ∃ (a q : Field) (Q : ℝ → ProbabilityMeasure ℝ),
      Nonempty (Elliptic a 1) ∧ Morrey.SpatialHolder 1 a s ∧
      PriceEquation a 1 Q ∧
      (∀ t ∈ Icc (0:ℝ) 1, SliceLaw (Q t) (fun x => q (t,x))) ∧
      (∀ x, q (0,x) = ProbabilityTheory.gaussianPDFReal 0 1 x) ∧
      ¬ OrderZero q ∧ ¬ MeasureDerivative q := by
  obtain ⟨F,hF⟩ := Frequency.fits hs.2
  obtain ⟨a,ha⟩ := F.admissible ⟨hs.1,hs.2.le⟩ hF
  obtain ⟨Q,hQ,hq⟩ := F.equation ha
  refine ⟨_,_,Q,ha.elliptic,ha.holder,hQ,hq,fun x => ?_,F.no_order ha.positive,
    F.no_measure ha.positive⟩
  simp [density,(F.early (show (0:ℝ) ≤ 1/2 by norm_num) x).2.1,base,
    ProbabilityTheory.gaussianPDFReal]

end Wave
end
end LSV.Calibration.CIR
