/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.FactorStatic
import LSV.Calibration.CIR.FactorDiagonal

/-!
# Using the affine backward solution under the calibrated path law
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

open FactorProbe HestonPreparation
variable {h} {r s t : ℝ}
namespace WeakSolution
variable (W : h.WeakSolution L)


include W in
theorem static_derivative (hφ : V5.Tests.Core φ) (hr : 0 < r) (ht : t ∈ Ioo 0 D.T) :
    HasDerivAt (expected D L (value r)) (expected D L (reaction P r) t) t := by
  have hc := W.expected_continuous (f := reaction P r) (by
    unfold reaction value Parameters.drift; fun_prop) (fun _ => P.reaction_bound hr)
  have he := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  refine (he.const_add (expected D L (value r) 0)).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu
  rw [W.static hφ hr (Ioo_subset_Icc_self hu),intervalIntegral.integral_of_le hu.1.le]

def backwardMean (D : Market) (P : Parameters) (L : ProbabilityMeasure (Paths D.T))
    (t r s : ℝ) :=
  ∫ z, P.phi t r s (Y D s z) ∂(L : Measure (Paths D.T))

include W in
theorem backward_diagonal (hφ : V5.Tests.Core φ) (hr : 0 < r) (ht : t ≤ D.T)
    (hs : s ∈ Ioo 0 t) : HasDerivAt (backwardMean D P L t r) 0 s := by
  let f := fun u v z => P.phi t r u (Y D v z)
  let g := fun u v z => P.speed t r u (Y D v z)
  refine Diagonal.diagonal (f := f) (g := g) (ν := (L : Measure (Paths D.T)))
    (B := P.speedBound r) hs ?_ ?_ ?_ ?_
  · intro u hu v _
    have hm : Measurable (P.phi t r u) := by unfold Parameters.phi cirPhi; fun_prop
    exact (integrable_const (1:ℝ)).mono' (hm.comp (Y_meas D v)).aestronglyMeasurable
      (W.Y_nonneg.mono fun z hz => P.phi_bound hr hu.2.le (hz v))
  · filter_upwards [W.Y_nonneg] with z hz v _ u hu
    exact ⟨(P.backward t hr).time u (Ioo_subset_Icc_self hu) _ (hz v),
      P.speed_bound hr hu.2.le (hz v)⟩
  · refine ae_of_all _ fun z => ?_
    have hc : ContinuousAt (fun w : ℝ × ℝ => (w.1,Y D w.2 z)) (s,s) :=
      continuousAt_fst.prodMk ((Y_continuous z).continuousAt.comp continuousAt_snd)
    have hh : ContinuousAt (Function.uncurry (P.speed t r) ∘
        (fun w : ℝ × ℝ => (w.1,Y D w.2 z))) (s,s) :=
      (P.speed_continuous hr (z := (s,Y D s z)) hs.2.le).comp
        (f := fun w : ℝ × ℝ => (w.1,Y D w.2 z)) hc
    exact hh
  have hd := W.static_derivative hφ (P.slope_bounds hr hs.2.le).1
    (show s ∈ Ioo 0 D.T from ⟨hs.1,hs.2.trans_le ht⟩)
  have he : (∫ z, g s s z ∂(L : Measure (Paths D.T))) =
      -(P.prefactor t r s * expected D L (reaction P (P.slope t r s)) s) := by
    rw [expected,← integral_const_mul,← integral_neg]
    exact integral_congr_ae (W.Y_nonneg.mono fun z hz => P.speed_eq _ _ _ (hz s))
  rw [he,neg_neg]
  refine (hd.const_mul (P.prefactor t r s)).congr_of_eventuallyEq (Eventually.of_forall fun v => ?_)
  change (∫ z, f s v z ∂(L : Measure (Paths D.T))) =
    P.prefactor t r s * expected D L (value (P.slope t r s)) v
  rw [expected,← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun z => P.phi_split _ _ _ _)

end WeakSolution
end Limit

end Sequence

end
end LSV.Calibration.CIR
