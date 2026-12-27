/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.PriceRows

/-!
# Covariation and progressive versions for both rotations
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

open OriginalLSVCoefficientValues
open LSV.Interval (integral_version martingale_completed)

namespace WeakSDE
variable {h} (S : h.WeakSDE L)


theorem factor_integral :
    (pathHorizon D.T).IsContinuousLocalUnitClockItoIntegral D.pos.le
      (L : Measure _) (natural D L) (fun t z => S.B z t)
      ((pathHorizon D.T).progressiveRealExtension D.pos.le
        (fun t z => P.σ * √(z t).2)) S.factorIntegral := by
  have hc : relativeCompletedFiltration (L : Measure _) (natural D L) = natural D L :=
    relativeCompletedFiltration_idempotent _ _
  have hp := adapted_path_coefficient_progressive (natural D L) id S.adapted _ (D.data P).meta'
  apply integral_version S.factorIto hc
    ((pathHorizon D.T).progressiveRealExtension_measurable D.pos.le _ _ hp)
  exact ae_of_all _ fun _ => Eventually.of_forall fun _ => rfl

theorem correlated (r : Point → ℝ) (hr : Measurable r)
    (he : ∀ t ∈ Icc 0 D.T, ∀ z, D.ρ (t,z.1) = r (t,z)) :
    Martingale (fun t z => S.W z t * S.B z t -
      (pathHorizon D.T).bracketDensityPrimitive ((pathHorizon D.T).progressiveRealExtension
        D.pos.le (fun t (z : Paths D.T) => r (t.val,z t))) t z) (natural D L) (L : Measure _) := by
  have hc : relativeCompletedFiltration (L : Measure _) (natural D L) = natural D L :=
    relativeCompletedFiltration_idempotent _ _
  apply martingale_completed S.correlation hc
  · intro t
    have hw := (S.priceBrownian.stronglyAdapted t).measurable.mono ((natural D L).le t) le_rfl
    have hb := (S.factorBrownian.stronglyAdapted t).measurable.mono ((natural D L).le t) le_rfl
    have hm := (pathHorizon D.T).progressiveRealExtension_measurable D.pos.le (natural D L) _
      (adapted_path_coefficient_progressive (natural D L) id S.adapted _ hr)
    exact (hw.mul hb).sub hm.stronglyMeasurable.integral_prod_left'.measurable
  intro t
  refine ae_of_all _ fun z => ?_
  dsimp only
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  let u := scalarTimeClamp D.T D.pos.le s
  have ht : s ∈ Icc 0 D.T := ⟨hs.1.le,hs.2.trans t.2.2⟩
  change D.ρ (s,(z u).1) = r (u.val,z u)
  rw [show u.val = s from scalarTimeClamp_value _ _ _ ht]
  exact he s ht _

theorem log_equation :
    ∀ᵐ z ∂(L : Measure (Paths D.T)), ∀ t : Icc (0:ℝ) D.T,
      (z t).1 = (z (origin D)).1 + S.priceIntegral z t +
        planarPathCoefficientIntegral (fun w => -Physical.price D h.p w/2) D.T D.pos.le t.val z := by
  filter_upwards [S.equations] with z hz t
  rw [(hz t).1]
  simp only [planarPathCoefficientIntegral,integral_div,integral_neg]
  ring

end WeakSDE

end Limit

end Sequence

end
end LSV.Calibration.CIR
