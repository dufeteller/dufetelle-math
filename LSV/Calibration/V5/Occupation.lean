/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.CoreEquation
import LSV.Interval.OccupationGenerator

/-!
# Generator identities for the occupation measure and the Borel quotient
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
open LSV.Interval (Point Cylinder Model point measurable_point Strong SectionDerivative)
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace LSV.Calibration.V5
noncomputable section

variable {d : Data} {P : Potential d} {D : Directions d} {ι : Type} [Fintype ι]

open LSV.Interval (cylinderPoint measurable_cylinderPoint)
variable {pn : ℕ → Cylinder → ℝ} {p : Cylinder → ℝ}


def Data.variance (d : Data) (p : Cylinder → ℝ) (w : Point) := d.effective p (cylinderPoint w)

def Data.covariance (d : Data) (p : Cylinder → ℝ) (w : Point) :=
  d.rho w * d.eta w * sqrt (d.variance p w)

def Data.action (d : Data) (p : Cylinder → ℝ) (f : smoothCompactTests) (w : Point) :=
  d.b w * dy f w.2 + (d.eta w)^2 / 2 * dy (dy f) w.2 +
    (d.variance p w / 2 * dx (dx f) w.2 + (-(d.variance p w / 2)) * dx f w.2) +
    d.covariance p w * dy (dx f) w.2

theorem Data.action_eq (d : Data) (p : Cylinder → ℝ) (f : smoothCompactTests) (w : Point) :
    d.action p f w = d.operator (d.variance p w) f w := by
  unfold action operator covariance
  ring

theorem Data.action_measurable (d : Data) (hp : Measurable p) (f : smoothCompactTests) :
    Measurable (d.action p f) := by
  have hm (g : smoothCompactTests) : Measurable (fun w : Point => g w.2) :=
    g.property.1.continuous.measurable.comp measurable_snd
  have hv := (d.measurable_effective hp).comp measurable_cylinderPoint
  have he := (d.meta'.pow_const (2 : ℕ)).div_const (2:ℝ)
  exact (((d.mb.mul (hm (dy f))).add (he.mul (hm (dy (dy f))))).add
    (((hv.div_const _).mul (hm (dx (dx f)))).add ((hv.div_const _).neg.mul (hm (dx f))))).add
      (((d.mrho.mul d.meta').mul hv.sqrt).mul (hm (dy (dx f))))

namespace DensityLimit

theorem finite_occupation (H : DensityLimit P pn p) : IsFiniteMeasure (d.scalarModel.occupation p) := by
  have : IsFiniteMeasure (d.scalarModel.cylinder.withDensity (fun z => ENNReal.ofReal (p z))) :=
    isFiniteMeasure_withDensity_ofReal H.strong.1.2
  unfold Model.occupation
  infer_instance

/-- The extra moment represented by R passes to the limit by Fatou,
without assuming continuity or lower semicontinuity of R. -/
theorem occupation_R (H : DensityLimit P pn p) (hp : Measurable p) (hp0 : ∀ z, 0 ≤ p z) :
    Integrable (fun w => P.R (Interval.Potential.ty w)) (d.scalarModel.occupation p) := by
  have hm : Measurable Interval.Potential.ty :=
    measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  apply (d.scalarModel.integrable_occupation hp hp0 _ (P.mR.comp hm)).mpr
  obtain ⟨K,hK⟩ := H.budget
  obtain ⟨ns,_,hae⟩ := LSV.exists_subsequence_ae_of_L1 pn p
    H.strong.2.1 H.strong.1 H.strong.2.2
  have hr : ∀ᵐ z ∂d.scalarModel.cylinder, 0 ≤ weightR P z :=
    d.scalarModel.ae_domain.mono fun _ hz => zero_le_one.trans (P.R_one (w := point _) hz)
  have hmr : Measurable (weightR P) := (P.mR.comp hm).comp measurable_point
  exact (LSV.nonnegative_fatou_bound (fun n z => weightR P z * pn (ns n) z)
    (fun z => weightR P z * p z) K (fun n => (hK (ns n)).1)
    (hmr.mul hp).aestronglyMeasurable
    (fun n => (hr.and (H.positive (ns n))).mono fun _ hz => mul_nonneg hz.1 hz.2)
    (hr.mono fun z hz => mul_nonneg hz (hp0 z)) (fun n => (hK (ns n)).2)
    (hae.mono fun z hz => hz.const_mul (weightR P z))).1

/-- The identified Borel coefficients are integrable before superposition. -/
theorem characteristics (H : DensityLimit P pn p) (B : Bounds P D) (A : Target d)
    (hp : Measurable p) (hp0 : ∀ z, 0 ≤ p z) :
    Integrable (d.variance p) (d.scalarModel.occupation p) ∧
    Integrable d.b (d.scalarModel.occupation p) ∧
    Integrable (fun w => d.eta w^2) (d.scalarModel.occupation p) ∧
    Integrable (fun w => d.rho w * d.eta w * Real.sqrt (d.variance p w)) (d.scalarModel.occupation p) := by
  obtain ⟨hx,hb,hy,hm⟩ := H.generator_fluxes B A
  obtain ⟨he,he'⟩ := H.effective_fluxes B A hp
  have hv : Measurable (d.variance p) :=
    (d.measurable_effective hp).comp measurable_cylinderPoint
  exact ⟨(d.scalarModel.integrable_occupation hp hp0 _ hv).mpr (hx.1.congr he),
    (d.scalarModel.integrable_occupation hp hp0 _ d.mb).mpr hb.1,
    (d.scalarModel.integrable_occupation hp hp0 _ (d.meta'.pow_const 2)).mpr hy.1,
    (d.scalarModel.integrable_occupation hp hp0 _ ((d.mrho.mul d.meta').mul hv.sqrt)).mpr
      (hm.1.congr he')⟩


theorem rhs_eq (h : DensityLimit P pn p) (B : Bounds P D) (A : Target d)
    (hp : Measurable p) (hp₀ : ∀ z, 0 ≤ p z)
    (μ : ProbabilityMeasure (ℝ × ℝ)) (f : smoothCompactTests)
    {t : ℝ} (ht : t ∈ Icc 0 d.T) :
    d.rhs μ p f t = Tests.value f μ +
      ∫ w in Model.past t, d.action p f w ∂d.scalarModel.occupation p := by
  have hm : MeasurableSet (Model.past t) := measurable_fst measurableSet_Ioc
  apply congrArg (Tests.value f μ + ·)
  rw [Model.total_integral _ (h.current B A f).1 ht,Model.occupation,
    setIntegral_map hm (d.action_measurable hp f).aestronglyMeasurable
      measurable_point.aemeasurable,restrict_withDensity (measurable_point hm),
    integral_withDensity_ofReal _ _ hp.aemeasurable (ae_of_all _ hp₀)]
  apply integral_congr_ae
  apply ae_restrict_of_ae
  filter_upwards [h.current_eq B A hp f] with z hz
  rw [d.action_eq]
  exact hz

end DensityLimit
end
end LSV.Calibration.V5
