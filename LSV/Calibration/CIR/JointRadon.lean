/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.JointExistence
import LSV.Calibration.CIR.FamilySolution

/-!
# Radon–Nikodym representative in the two orders of the space-time coordinates
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

namespace FirstMoment
open Transition (largePart remainder)
variable {D : Market} {P : Parameters} {μ : ProbabilityMeasure (ℝ × ℝ)}
  {b C s t r : ℝ} {n : ℕ}

open LSV.Interval.Clock (Paths)
open Sequence.Limit.WeakSolution (scale scales firstBudget)

open ProbabilityTheory
open LSV.Interval (Cylinder Model cylinderPoint measurable_cylinderPoint)

open Compensation (Site)
open Rigidity (Admissible)
open Young (R S draw sizeBiased)
open V5 (dx dy)
open LSV.Interval (point Point measurable_point)
open FirstMoment.Projection (v mixed timesId multiplier)

namespace Young
variable {F : ∀ n, Step D P μ n} (L : Young F)
  (hi : Integrable Prod.snd (μ : Measure (ℝ × ℝ)))

variable (hac : L.spaceTime ≪ (D.model P).cylinder)


def density (z : Cylinder) := (L.spaceTime.rnDeriv (D.model P).cylinder z).toReal

theorem density_meas : Measurable L.density := (Measure.measurable_rnDeriv ..).ennreal_toReal
theorem density_nonneg (z : Cylinder) : 0 ≤ L.density z := ENNReal.toReal_nonneg
theorem density_int : Integrable L.density (D.model P).cylinder := Measure.integrable_toReal_rnDeriv

theorem point_map : L.spaceTime.map LSV.Interval.point = L.timesJoint := by
  rw [spaceTime,Measure.map_map measurable_point measurable_cylinderPoint]
  exact Measure.map_id

theorem map_volume (d : Model) : d.cylinder.map LSV.Interval.point = d.clock.prod d.plane := by
  rw [Model.cylinder,d.base_eq]
  exact (measurePreserving_prodAssoc d.clock (volume : Measure ℝ) d.factor).map_eq

include hac

theorem density_law :
    (D.model P).cylinder.withDensity (fun z => ENNReal.ofReal (L.density z)) = L.spaceTime := by
  refine (withDensity_congr_ae ?_).trans (Measure.withDensity_rnDeriv_eq _ _ hac)
  filter_upwards [L.spaceTime.rnDeriv_lt_top (D.model P).cylinder] with z hz
  exact ENNReal.ofReal_toReal hz.ne

include hi in
theorem density_weight :
    Integrable (fun z => z.2*L.density z) (D.model P).cylinder := by
  refine ((integrable_toReal_rnDeriv_mul_iff hac).mpr (L.integrable hi)).congr ?_
  exact ae_of_all _ fun z => mul_comm ..

theorem density_time :
    L.timesJoint = ((D.model P).clock.prod (D.model P).plane).withDensity
      (fun z => ENNReal.ofReal (L.density (cylinderPoint z))) := by
  rw [← L.point_map,← L.density_law hac,← map_volume]
  ext E he
  rw [Measure.map_apply measurable_point he,withDensity_apply _ (measurable_point he),
    withDensity_apply _ he,setLIntegral_map he
      (show Measurable (fun z : Point => ENNReal.ofReal (L.density (cylinderPoint z))) from
        L.density_meas.ennreal_ofReal.comp measurable_cylinderPoint) measurable_point]
  rfl

theorem slice_mass {E : Set (ℝ × ℝ)} (he : MeasurableSet E) :
    ∀ᵐ t ∂(D.model P).clock, (L.law t : Measure (ℝ × ℝ)) E =
      (D.model P).sliceLaw L.density t E := by
  have hm : Measurable (fun z : Point => ENNReal.ofReal (L.density (cylinderPoint z))) :=
    L.density_meas.ennreal_ofReal.comp measurable_cylinderPoint
  have hs : (fun t => L.dateKernel t E) =ᵐ[(D.model P).clock]
      fun t => ∫⁻ y in E, ENNReal.ofReal (L.density (cylinderPoint (t,y))) ∂(D.model P).plane := by
    refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite
      ((Measure.measurable_coe he).comp L.dateKernel.measurable)
      hm.lintegral_prod_right' ?_
    intro A hA _
    rw [← Measure.compProd_apply_prod hA he,← MeasureTheory.lintegral_prod _ hm.aemeasurable,
      Measure.prod_restrict,← withDensity_apply _ (hA.prod he)]
    exact congrArg (fun m : Measure Point => m (A ×ˢ E)) (L.density_time hac)
  filter_upwards [hs] with t ht
  rw [Model.sliceLaw,withDensity_apply _ he]
  exact ht

theorem density_slices : ∀ᵐ t ∂(D.model P).clock,
    (L.law t : Measure (ℝ × ℝ)) = (D.model P).sliceLaw L.density t := by
  filter_upwards [ae_all_iff.mpr (fun a : ℚ => ae_all_iff.mpr fun b : ℚ =>
    ae_all_iff.mpr fun c : ℚ => ae_all_iff.mpr fun d : ℚ =>
      L.slice_mass hac (E := Ioo (a:ℝ) b ×ˢ Ioo (c:ℝ) d) (measurableSet_Ioo.prod measurableSet_Ioo))]
    with t ht
  exact Rigidity.rectangle_ext ht

end Young

end FirstMoment

end
end LSV.Calibration.CIR
