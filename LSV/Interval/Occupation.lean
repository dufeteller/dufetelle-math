/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.Conditioning
import LSV.Interval.Gradient

/-!
# Characteristics and logarithmic estimates under one occupation measure

The measure used for the estimates is defined directly from the strong
density limit. The only weak identity used for the boundary estimates is
the terminal-time balance of the bounded primitives.
-/

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false

namespace LSV.Interval
noncomputable section

def cylinderPoint (w : Point) : Cylinder := ((w.1,w.2.1),w.2.2)

theorem measurable_cylinderPoint : Measurable cylinderPoint :=
  (measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk
    (measurable_snd.comp measurable_snd)

def Model.occupation (d : Model) (p : Cylinder → ℝ) : Measure Point :=
  (d.cylinder.withDensity fun z => ENNReal.ofReal (p z)).map point

def Model.variance (d : Model) (p : Cylinder → ℝ) (w : Point) : ℝ :=
  d.effective p (cylinderPoint w)

variable {d : Model} {P : Potential d} {D : Directions d}
  {pn : ℕ → Cylinder → ℝ} {p : Cylinder → ℝ}

theorem Model.occupation_domain (d : Model) (p : Cylinder → ℝ) :
    ∀ᵐ w ∂d.occupation p, w ∈ d.domain := by
  have hd : MeasurableSet d.domain :=
    (measurable_fst measurableSet_Icc).inter
      ((measurable_snd.comp measurable_snd) d.isOpen.measurableSet)
  exact (ae_map_iff measurable_point.aemeasurable hd).mpr
    ((withDensity_absolutelyContinuous _ _).ae_le d.ae_domain)

theorem Model.integrable_occupation (d : Model) (hp : Measurable p)
    (hp0 : ∀ z, 0 ≤ p z) (f : Point → ℝ) (hf : Measurable f) :
    Integrable f (d.occupation p) ↔
    Integrable (fun z => f (point z) * p z) d.cylinder := by
  unfold occupation
  rw [integrable_map_measure hf.aestronglyMeasurable measurable_point.aemeasurable,
    integrable_withDensity_iff_integrable_smul₀' hp.aemeasurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [Function.comp_apply, ENNReal.toReal_ofReal (hp0 _), smul_eq_mul, mul_comm]

namespace DensityLimit

theorem finite_occupation (H : DensityLimit P pn p) : IsFiniteMeasure (d.occupation p) := by
  have : IsFiniteMeasure (d.cylinder.withDensity (fun z => ENNReal.ofReal (p z))) :=
    isFiniteMeasure_withDensity_ofReal H.strong.1.2
  unfold Model.occupation
  infer_instance

/-- The extra moment represented by R passes to the limit by Fatou,
without assuming continuity or lower semicontinuity of R. -/
theorem occupation_R (H : DensityLimit P pn p) (hp : Measurable p) (hp0 : ∀ z, 0 ≤ p z) :
    Integrable (fun w => P.R (Potential.ty w)) (d.occupation p) := by
  have hm : Measurable Potential.ty :=
    measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  apply (d.integrable_occupation hp hp0 _ (P.mR.comp hm)).mpr
  obtain ⟨K,hK⟩ := H.budget
  obtain ⟨ns,_,hae⟩ := LSV.exists_subsequence_ae_of_L1 pn p
    H.strong.2.1 H.strong.1 H.strong.2.2
  have hr : ∀ᵐ z ∂d.cylinder, 0 ≤ weightR P z :=
    d.ae_domain.mono fun _ hz => (P.R_pos hz.1 hz.2).le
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
    Integrable (d.variance p) (d.occupation p) ∧
    Integrable d.b (d.occupation p) ∧
    Integrable (fun w => d.eta w^2) (d.occupation p) ∧
    Integrable (fun w => d.rho w * d.eta w * Real.sqrt (d.variance p w)) (d.occupation p) := by
  obtain ⟨hx,hb,hy,hm⟩ := H.generator_fluxes B A
  obtain ⟨he,he'⟩ := H.effective_fluxes B A hp
  have hv : Measurable (d.variance p) :=
    (d.measurable_effective hp).comp measurable_cylinderPoint
  exact ⟨(d.integrable_occupation hp hp0 _ hv).mpr (hx.1.congr he),
    (d.integrable_occupation hp hp0 _ d.mb).mpr hb.1,
    (d.integrable_occupation hp hp0 _ (d.meta'.pow_const 2)).mpr hy.1,
    (d.integrable_occupation hp hp0 _ ((d.mrho.mul d.meta').mul hv.sqrt)).mpr
      (hm.1.congr he')⟩

/-- The generator error and every admissible Sobolev cutoff error have
integrable majorants for this same limit. There is no r-dependent choice
of a subsequence or of a conditional moment. -/
theorem boundary_control (H : DensityLimit P pn p) (B : Bounds P D) (A : Target d)
    (hp : Measurable p) (hp0 : ∀ z, 0 ≤ p z)
    {μ₀ μT : ProbabilityMeasure (ℝ × ℝ)} (h₀ : P.Initial μ₀)
    (hT : ∀ᵐ w ∂(μT : Measure (ℝ × ℝ)), w.2 ∈ d.I)
    (hbal : P.TruncatedBalance μ₀ μT (d.occupation p)) :
    Integrable P.action (d.occupation p) ∧
    Integrable P.energy (d.occupation p) ∧
    Integrable (fun w => |d.eta w * P.phiY (Potential.ty w)| *
      (d.eta w + Real.sqrt (d.variance p w))) (d.occupation p) ∧
    ∀ r : ℝ, B.Allows r →
      Integrable (fun w => |P.phiY (Potential.ty w)|^r) (d.occupation p) := by
  have := H.finite_occupation
  have hdom := d.occupation_domain p
  obtain ⟨hi,he,_⟩ := P.log_confinement h₀ hT hdom hbal
  refine ⟨hi,he,?_,fun _ hr => B.barrier_gradient hr hdom (H.occupation_R hp hp0) he⟩
  obtain ⟨hv,_,hy,_⟩ := H.characteristics B A hp hp0
  have mt : Measurable Potential.ty :=
    measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  have mp : Measurable (fun w => P.phiY (Potential.ty w)) :=
    (P.my.comp mt).div (P.mU.comp mt)
  have mv : Measurable (d.variance p) :=
    (d.measurable_effective hp).comp measurable_cylinderPoint
  apply ((he.add hy).add hv).mono'
    ((continuous_abs.measurable.comp (d.meta'.mul mp)).mul
      (d.meta'.add mv.sqrt)).aestronglyMeasurable
  filter_upwards [hdom] with w hw
  have het : 0 < d.eta w := d.eta_pos _ hw.1 _ _ hw.2
  have hva : 0 < d.variance p w := d.effective_positive A p (z := cylinderPoint w) hw
  let u := d.eta w * P.phiY (Potential.ty w)
  change ‖|u| * (d.eta w + Real.sqrt (d.variance p w))‖ ≤ u^2 + d.eta w^2 + d.variance p w
  rw [Real.norm_of_nonneg (by positivity)]
  nlinarith [sq_abs u, sq_nonneg (|u| - d.eta w),
    sq_nonneg (|u| - Real.sqrt (d.variance p w)),Real.sq_sqrt hva.le]

end DensityLimit
end
end LSV.Interval
