/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.PriceRows

/-!
# Physical and exponentiated price integrals on the closed half-line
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

theorem price_integral :
    (pathHorizon D.T).IsContinuousLocalUnitClockItoIntegral D.pos.le
      (L : Measure _) (natural D L) (fun t z => S.W z t)
      ((pathHorizon D.T).progressiveRealExtension D.pos.le
        (fun t z => sqrt (Physical.price D h.p (t.val,z t)))) S.priceIntegral := by
  have hc : relativeCompletedFiltration (L : Measure _) (natural D L) = natural D L :=
    relativeCompletedFiltration_idempotent _ _
  have hp := adapted_path_coefficient_progressive (natural D L) id S.adapted
    (fun w => sqrt (Physical.price D h.p w)) (Physical.entries_measurable D P h.p h.measurable 0).sqrt
  apply integral_version S.priceIto hc
    ((pathHorizon D.T).progressiveRealExtension_measurable D.pos.le _ _ hp)
  refine ae_of_all _ fun z => ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  let t := scalarTimeClamp D.T D.pos.le s
  change sqrt (Physical.price D h.p (s,z t)) = sqrt (Physical.price D h.p (t.val,z t))
  rw [show t.val = s from scalarTimeClamp_value _ _ _ ⟨hs.1.le,hs.2⟩]


theorem exponential_integral (hn : ∀ᵐ z ∂(L : Measure (Paths D.T)), ∀ t, 0 ≤ (z t).2) :
    (pathHorizon D.T).HasCashIntegral D.pos.le (h.cash)
      (L : Measure _) (natural D L) id (fun t z => S.W z t) := by
  let X (z : Paths D.T) : C(Icc (0:ℝ) D.T, ℝ) :=
    ⟨fun t => (z t).1,continuous_fst.comp z.continuous⟩
  let k := fun (t : Icc (0:ℝ) D.T) (z : Paths D.T) => sqrt (Physical.price D h.p (t.val,z t))
  have hk : IsStronglyProgressive (natural D L) k :=
    adapted_path_coefficient_progressive (natural D L) id S.adapted
      (fun w => sqrt (Physical.price D h.p w)) (Physical.entries_measurable D P h.p h.measurable 0).sqrt
  have hc : relativeCompletedFiltration (L : Measure _) (natural D L) = natural D L :=
    relativeCompletedFiltration_idempotent _ _
  have hx : StronglyAdapted (natural D L) (fun t z => X z t) := fun t => (S.adapted t).fst
  have he : ∀ᵐ z ∂(L : Measure _), ∀ t : Icc (0:ℝ) D.T,
      X z t = X z (origin D) + S.priceIntegral z t -
        (pathHorizon D.T).bracketDensityPrimitive
          (fun s z => ((pathHorizon D.T).progressiveRealExtension D.pos.le k s z)^2) t z / 2 := by
    filter_upwards [hn,S.equations] with z hz he t
    have hu : (pathHorizon D.T).bracketDensityPrimitive
          (fun s z => ((pathHorizon D.T).progressiveRealExtension D.pos.le k s z)^2) t z =
        planarPathCoefficientIntegral (Physical.price D h.p) D.T D.pos.le t.val z := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      let u := scalarTimeClamp D.T D.pos.le s
      have hp : 0 ≤ Physical.price D h.p (u.val,z u) :=
        div_nonneg (mul_nonneg (D.H.positive.le.trans (D.H.bounds _ u.2 _).1) (hz u))
          (Physical.mean_pos _ _).le
      change sqrt (Physical.price D h.p (u.val,z u))^2 = Physical.price D h.p (s,z u)
      rw [Real.sq_sqrt hp,show u.val = s from scalarTimeClamp_value _ _ _ ⟨hs.1.le,hs.2.trans t.2.2⟩]
    rw [hu]
    exact (he t).1.trans (by change _ = (z (origin D)).1 + _ - _; ring)
  have hj := S.price_integral.exponential_price (hT := D.pos) S.priceBrownian
    (fun z => (S.W z).continuous) hk X hx he
  dsimp only at hj
  erw [hc] at hj
  have hm := adapted_path_coefficient_progressive (natural D L) id S.adapted _ h.cash_measurable
  refine ⟨_,integral_version hj hc
    ((pathHorizon D.T).progressiveRealExtension_measurable D.pos.le _ _ hm) ?_,
    ae_of_all _ fun z t => ?_⟩
  refine ae_of_all _ fun z => ae_of_all _ fun s => ?_
  let t := scalarTimeClamp D.T D.pos.le s
  change exp (z t).1 * √(D.a (t.val,(z t).1)*(z t).2/Physical.mean h.p (t.val,(z t).1)) =
    h.cash (t.val,z t)
  have ha := D.H.positive.le.trans (D.H.bounds _ t.2 (z t).1).1
  rw [Real.sqrt_div' _ (Physical.mean_pos _ _).le,Real.sqrt_mul ha]
  simp only [cash]
  ring
  exact (add_sub_cancel _ _).symm

end WeakSDE

end Limit

end Sequence

end
end LSV.Calibration.CIR
