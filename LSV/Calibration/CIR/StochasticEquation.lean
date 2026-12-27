/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.BandCoefficients

/-!
# Physical stochastic equations with correlated Brownian motions
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5 (tests penalty penalty_pos)
variable {D : Market} {P : Parameters} {μ : ProbabilityMeasure (ℝ × ℝ)}
  {φ : ℕ → smoothCompactTests}

namespace Sequence
variable (F : Sequence D P μ φ)

open LSV.Interval (Cylinder Model)

open LSV.Interval (Point cylinderPoint measurable_cylinderPoint Clock LinearCurve sliceAverage
  testDx testDy)
open scoped ContDiff
open V5 (dx dy)
namespace Limit
variable {F} (h : F.Limit)

open ProbabilityTheory LSV.Interval.Clock
open LSV.Interval (pathHorizon timeOccupation Diffusion martingale_version)
variable {L : ProbabilityMeasure (Paths D.T)}

open V5 (along Signal state_adapted along_measurable)

abbrev natural (D : Market) (L : ProbabilityMeasure (Paths D.T)) :=
  relativeCompletedFiltration (L : Measure (Paths D.T)) (planarNaturalPathFiltration D.T)

def origin (D : Market) : Icc (0:ℝ) D.T := ⟨0,le_rfl,D.pos.le⟩

structure WeakSDE (h : F.Limit) (L : ProbabilityMeasure (Paths D.T)) where
  W : Signal D.T
  B : Signal D.T
  priceIntegral : Signal D.T
  factorIntegral : Signal D.T
  adapted : StronglyAdapted (natural D L) (fun t (z : Paths D.T) => z t)
  integrable : ∀ᵐ z ∂(L : Measure (Paths D.T)),
    IntegrableOn (fun s => along (D.data P) (Physical.price D h.p) s z) (Ioc 0 D.T) ∧
    IntegrableOn (fun s => along (D.data P) (D.data P).b s z) (Ioc 0 D.T) ∧
    IntegrableOn (fun s => (along (D.data P) (D.data P).eta s z)^2) (Ioc 0 D.T)
  priceBrownian : FiniteHorizonBrownian D.T D.pos.le (L : Measure _)
    (natural D L) (fun t z => W z t)
  factorBrownian : FiniteHorizonBrownian D.T D.pos.le (L : Measure _)
    (natural D L) (fun t z => B z t)
  correlation : Martingale (fun t z => W z t * B z t -
    planarPathCoefficientIntegral (D.data P).rho D.T D.pos.le t.val z)
    (natural D L) (L : Measure _)
  priceIto : (pathHorizon D.T).IsContinuousLocalUnitClockItoIntegral D.pos.le
    (L : Measure _) (natural D L) (fun t z => W z t)
    (along (D.data P) (fun w => Real.sqrt (Physical.price D h.p w))) priceIntegral
  factorIto : (pathHorizon D.T).IsContinuousLocalUnitClockItoIntegral D.pos.le
    (L : Measure _) (natural D L) (fun t z => B z t) (along (D.data P) (D.data P).eta) factorIntegral
  equations : ∀ᵐ z ∂(L : Measure (Paths D.T)), ∀ t : Icc (0:ℝ) D.T,
    (z t).1 = (z (origin D)).1 -
      planarPathCoefficientIntegral (Physical.price D h.p) D.T D.pos.le t.val z / 2 + priceIntegral z t ∧
    (z t).2 = (z (origin D)).2 +
      planarPathCoefficientIntegral (D.data P).b D.T D.pos.le t.val z + factorIntegral z t


theorem price_compensated (t : Icc (0:ℝ) D.T) (z : Paths D.T) :
    h.field.pathCompensated D.T D.pos.le 0 t z =
      (z t).1 - (z (origin D)).1 +
        planarPathCoefficientIntegral (Physical.price D h.p) D.T D.pos.le t.val z / 2 := by
  simp only [PlanarCoefficientField.pathCompensated,planarPathCoordinate,field,origin,
    Matrix.cons_val_zero,ite_true,planarPathCoefficientIntegral,integral_div,integral_neg]
  ring

theorem band_compensated (i : Fin 2) (t : Icc (0:ℝ) D.T) {z : Paths D.T}
    (hz : ∀ᵐ r ∂(D.model P).clock, 0 < (z (scalarTimeClamp D.T D.pos.le r)).2) :
    h.bandField.pathCompensated D.T D.pos.le i t z =
      h.field.pathCompensated D.T D.pos.le i t z := by
  unfold PlanarCoefficientField.pathCompensated
  congr 1
  apply integral_congr_ae
  have hs : volume.restrict (Ioc 0 t.val) ≤ (D.model P).clock :=
    Measure.restrict_mono (Ioc_subset_Icc_self.trans (Icc_subset_Icc le_rfl t.2.2)) le_rfl
  filter_upwards [ae_mono hs hz] with r hr
  simp only [bandField,Function.comp_apply,(D.data P).anchored_eq
    (w := (r,z (scalarTimeClamp D.T D.pos.le r))) hr]

end Limit

end Sequence

end
end LSV.Calibration.CIR
