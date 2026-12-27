/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.FixedMean

/-!
# Replacing an almost everywhere version of the mean along a calibrated path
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

open LSV.Interval (Point cylinderPoint measurable_cylinderPoint Clock LinearCurve sliceAverage
  testDx testDy)
open scoped ContDiff
open V5 (dx dy)
namespace Curve
variable {F} (h : F.Curve)

open ProbabilityTheory LSV.Interval.Clock
open LSV.Interval (pathHorizon timeOccupation Diffusion martingale_version)
variable {L : ProbabilityMeasure (Paths D.T)}

open V5 (along Signal state_adapted along_measurable)

open OriginalLSVCoefficientValues
open LSV.Interval (integral_version martingale_completed)

variable {h} {c : Convention D} {U : Paths D.T → Paths D.T}
  {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
  {ℱ : Filtration (Icc (0:ℝ) D.T) (inferInstance : MeasurableSpace Ω)}
  {X Y W : Ω → Paths D.T}


open LSV.Interval (point measurable_point)
open Physical
variable {g k : F.Curve} {Q : ProbabilityMeasure (Paths D.T)} {ξ : Ω → ℝ × ℝ}


theorem Realizes.fixed_cash (r : g.Realizes Q c ν ℱ ξ W X)
    (e : h.SameMean g) (hc : relativeCompletedFiltration ν ℱ = ℱ) :
    h.DrivenCash c ν ℱ X W := by
  let d := pathHorizon D.T
  let A (b : Point → ℝ) (t : Icc (0:ℝ) D.T) (o : Ω) := b (t.val,X o t)
  have hp (b : Point → ℝ) (hb : Measurable b) : IsStronglyProgressive ℱ (A b) := by
    have H := r.adapted.isStronglyProgressive_of_continuous fun o => (X o).continuous
    intro t
    exact (hb.comp ((measurable_subtype_coe.comp (measurable_subtype_coe.comp measurable_fst)).prodMk
      (H t).measurable)).stronglyMeasurable
  have he (b b' : Point → ℝ) (hh : ∀ z, g.cash z = h.cash z → b z = b' z) :
      ∀ᵐ o ∂ν, (fun s => d.progressiveRealExtension D.pos.le (A b) s o)
        =ᵐ[volume.restrict (Ioc 0 D.T)] fun s => d.progressiveRealExtension D.pos.le (A b') s o := by
    filter_upwards [r.cash_eq e] with o ho
    filter_upwards [ho,ae_restrict_mem measurableSet_Ioc] with t ht ht'
    change b ((scalarTimeClamp D.T D.pos.le t).val, observe D t (X o)) =
      b' ((scalarTimeClamp D.T D.pos.le t).val, observe D t (X o))
    rw [scalarTimeClamp_value D.T D.pos.le t (Ioc_subset_Icc_self ht')]
    exact hh _ ht
  obtain ⟨J,K,hJ,hK,hs⟩ := r.cash
  refine ⟨J,K,hJ.congr_integrand_occupation_ae hc
    (d.progressiveRealExtension_measurable D.pos.le ℱ _ (hp _ (h.cashRow c).diffusion₁_measurable))
    (he (g.cashRow c).diffusion₁ _ ?_),hK.congr_integrand_occupation_ae hc
    (d.progressiveRealExtension_measurable D.pos.le ℱ _ (hp _ (h.cashRow c).diffusion₂_measurable))
    (he (g.cashRow c).diffusion₂ _ ?_),hs⟩
  all_goals intro z hz; simp only [cashRow,hz]

end Curve
end Reference
end
end LSV.Calibration.CIR
