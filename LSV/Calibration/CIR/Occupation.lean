/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.CoreEquation
import LSV.Interval.OccupationGenerator

/-!
# Generator identities for the selected CIR occupation measure
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section


open LSV.Interval (Cylinder point Point Model cylinderPoint measurable_cylinderPoint measurable_point)
open V5 (dx dy)
namespace Physical
variable (D : Market) (P : Parameters)

def price (p : Cylinder → ℝ) (w : Point) := variance D p (cylinderPoint w)

def covariance (p : Cylinder → ℝ) (w : Point) :=
  (D.data P).rho w * (D.data P).eta w * sqrt (price D p w)

def action (p : Cylinder → ℝ) (f : smoothCompactTests) (w : Point) :=
  (D.data P).b w * dy f w.2 + ((D.data P).eta w)^2 / 2 * dy (dy f) w.2 +
    (price D p w / 2 * dx (dx f) w.2 + (-(price D p w / 2)) * dx f w.2) +
    covariance D P p w * dy (dx f) w.2

theorem action_eq (p : Cylinder → ℝ) (f : smoothCompactTests) (w : Point) :
    action D P p f w = (D.data P).operator (price D p w) f w := by
  unfold action V5.Data.operator covariance
  ring

theorem action_measurable {p : Cylinder → ℝ} (hp : Measurable p) (f : smoothCompactTests) :
    Measurable (action D P p f) := by
  have hm (g : smoothCompactTests) : Measurable (fun w : Point => g w.2) :=
    g.property.1.continuous.measurable.comp measurable_snd
  have hv := (variance_measurable D hp).comp measurable_cylinderPoint
  have he := ((D.data P).meta'.pow_const (2 : ℕ)).div_const (2:ℝ)
  exact ((((D.data P).mb.mul (hm (dy f))).add (he.mul (hm (dy (dy f))))).add
    (((hv.div_const _).mul (hm (dx (dx f)))).add ((hv.div_const _).neg.mul (hm (dx f))))).add
      ((((D.data P).mrho.mul (D.data P).meta').mul hv.sqrt).mul (hm (dy (dx f))))

end Physical


open V5 (tests penalty penalty_pos)
variable {D : Market} {P : Parameters} {μ : ProbabilityMeasure (ℝ × ℝ)}
  {φ : ℕ → smoothCompactTests}

namespace Sequence
variable (F : Sequence D P μ φ)

open LSV.Interval (Cylinder Model)

open LSV.Interval (Strong point measurable_point)

namespace Limit
variable {F} (L : F.Limit)

theorem characteristics :
    Integrable (Physical.price D L.p) ((D.model P).occupation L.p) ∧
    Integrable (D.data P).b ((D.model P).occupation L.p) ∧
    Integrable (fun w => (D.data P).eta w^2) ((D.model P).occupation L.p) ∧
    Integrable (fun w => (D.data P).rho w * (D.data P).eta w * Real.sqrt (Physical.price D L.p w)) ((D.model P).occupation L.p) := by
  obtain ⟨hx,hb,hy,hm⟩ := L.generator_fluxes
  obtain ⟨he,he'⟩ := L.effective_fluxes
  have hv : Measurable (Physical.price D L.p) :=
    (Physical.variance_measurable D L.measurable).comp measurable_cylinderPoint
  exact ⟨((D.model P).integrable_occupation L.measurable L.nonnegative _ hv).mpr (hx.1.congr he),
    ((D.model P).integrable_occupation L.measurable L.nonnegative _ (D.data P).mb).mpr hb.1,
    ((D.model P).integrable_occupation L.measurable L.nonnegative _ ((D.data P).meta'.pow_const 2)).mpr hy.1,
    ((D.model P).integrable_occupation L.measurable L.nonnegative _ (((D.data P).mrho.mul (D.data P).meta').mul hv.sqrt)).mpr
      (hm.1.congr he')⟩


theorem rhs_eq (f : smoothCompactTests)
    {t : ℝ} (ht : t ∈ Icc 0 (D.data P).T) :
    (D.data P).rhs μ L.p f t = V5.Tests.value f μ +
      ∫ w in Model.past t, Physical.action D P L.p f w ∂(D.model P).occupation L.p := by
  have hm : MeasurableSet (Model.past t) := measurable_fst measurableSet_Ioc
  apply congrArg (V5.Tests.value f μ + ·)
  rw [Model.total_integral _ (L.current f).1 ht,Model.occupation,
    setIntegral_map hm (Physical.action_measurable D P L.measurable f).aestronglyMeasurable
      measurable_point.aemeasurable,restrict_withDensity (measurable_point hm),
    integral_withDensity_ofReal _ _ L.measurable.aemeasurable (ae_of_all _ L.nonnegative)]
  apply integral_congr_ae
  apply ae_restrict_of_ae
  filter_upwards [L.current_eq f] with z hz
  rw [Physical.action_eq]
  exact hz

end Limit

end Sequence

end
end LSV.Calibration.CIR
