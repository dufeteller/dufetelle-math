/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.CurveProbes
import LSV.Calibration.CIR.CurveBandComparison
import LSV.Calibration.CIR.StripWindow

/-!
# Exact pricing of endpoint and central errors against the occupation measure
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
variable (h) (S : Strip D)


theorem first_eq :
    ∀ᵐ z ∂(D.model P).base, first h.p z = F.q.q z * mean h.p z := by
  filter_upwards [h.identify.1,Sequence.Limit.dates D P] with z hz ht
  have hp := F.q.positive _ ht z.2
  rw [hz,mul_div_cancel₀ _ hp.ne']

def charge (E G : ℝ × ℝ → ℝ) (w : Point) :=
  E (w.1,w.2.1)*w.2.2 + G (w.1,w.2.1)

theorem charge_measurable {E G : ℝ × ℝ → ℝ} (he : Measurable E) (hg : Measurable G) :
    Measurable (charge E G) := by unfold charge; fun_prop

theorem charge_integral {E G : ℝ × ℝ → ℝ} (he : Measurable E) (hg : Measurable G)
    (he₀ : ∀ z, 0 ≤ E z) (hg₀ : ∀ z, 0 ≤ G z)
    (hi : Integrable (fun z => E z * (F.q.q z * mean h.p z) + G z * F.q.q z)
      (D.model P).base) :
    Integrable (charge E G) ((D.model P).occupation h.p) ∧
      (∫ w, charge E G w ∂(D.model P).occupation h.p) =
        ∫ z, E z * (F.q.q z * mean h.p z) + G z * F.q.q z ∂(D.model P).base := by
  let f (z : Cylinder) := charge E G (point z) * h.p z
  have hm := charge_measurable he hg
  have hf : Measurable f := (hm.comp measurable_point).mul h.measurable
  have hp : ∀ᵐ z ∂(D.model P).base, ∀ᵐ y ∂ray, 0 ≤ f (z,y) := by
    refine ae_of_all _ fun z => ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    exact mul_nonneg (add_nonneg (mul_nonneg (he₀ _) (le_of_lt hy)) (hg₀ _)) (h.nonnegative _)
  have hh : ∀ᵐ z ∂(D.model P).base, Integrable (fun y => f (z,y)) ray ∧
      (∫ y, f (z,y) ∂ray) = E z * (F.q.q z * mean h.p z) + G z * F.q.q z := by
    filter_upwards [h.weighted_density.prod_right_ae,h.density.prod_right_ae,
      h.first_eq,h.marginal_eq] with z hv hu h₁ h₂
    have hu' : Integrable (fun y => h.p (z,y)) ray := hu
    have hv' : Integrable (fun y => y*h.p (z,y)) ray := hv
    have heq : (fun y => f (z,y)) =
        fun y => E z * (y*h.p (z,y)) + G z * h.p (z,y) := by
      funext y
      change (E z*y+G z)*h.p (z,y) = _
      ring
    rw [heq,integral_add (hv'.const_mul _) (hu'.const_mul _),
      integral_const_mul,integral_const_mul,← h₁,← h₂]
    exact ⟨(hv'.const_mul _).fun_add (hu'.const_mul _),rfl⟩
  have hj : Integrable f (D.model P).cylinder := by
    refine (integrable_prod_iff hf.aestronglyMeasurable).2 ⟨hh.mono fun _ hz => hz.1,hi.congr ?_⟩
    filter_upwards [hh,hp] with z hz hz'
    refine hz.2.symm.trans (integral_congr_ae ?_)
    exact hz'.mono fun _ hy => (Real.norm_of_nonneg hy).symm
  refine ⟨((D.model P).integrable_occupation h.measurable h.nonnegative _ hm).2 hj,?_⟩
  rw [Model.occupation,integral_map measurable_point.aemeasurable hm.aestronglyMeasurable,
    integral_withDensity_ofReal _ _ h.measurable.aemeasurable (ae_of_all _ h.nonnegative)]
  refine Eq.trans ?_ ((integral_prod f hj).trans (integral_congr_ae (hh.mono fun _ hz => hz.2)))
  apply integral_congr_ae
  exact ae_of_all _ fun z => mul_comm _ _

end Curve

end Reference

end
end LSV.Calibration.CIR
