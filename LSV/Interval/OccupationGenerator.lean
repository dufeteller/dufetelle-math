/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.CurveRecovery
import LSV.Interval.Occupation

/-!
# Reassemble the limiting generator under a single occupation measure

The three columns used for convergence are expressed using the actual
diffusion matrix. All formulas concern the same Borel conditional moment.
-/

open MeasureTheory Set Real Filter
open scoped Topology
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

variable {d : Model} {P : Potential d} {D : Directions d}
  {p : Cylinder → ℝ} {pn : ℕ → Cylinder → ℝ}

def Model.cross (d : Model) (p : Cylinder → ℝ) (w : Point) :=
  d.rho w * d.eta w * sqrt (d.variance p w)

def InteriorTest.action (f : InteriorTest d) (p : Cylinder → ℝ) (w : Point) :=
  d.b w * f.dy.φ w.2 + (d.eta w)^2 / 2 * f.dy.dy.φ w.2 +
    (d.variance p w / 2 * f.dx.dx.φ w.2 + (-(d.variance p w / 2)) * f.dx.φ w.2) +
    d.cross p w * f.dx.dy.φ w.2

def Model.past (t : ℝ) := {w : Point | w.1 ∈ Ioc 0 t}

theorem InteriorTest.action_measurable (f : InteriorTest d) (hp : Measurable p) :
    Measurable (f.action p) := by
  have hm (g : InteriorTest d) : Measurable (fun w : Point => g.φ w.2) :=
    g.φ.property.1.continuous.measurable.comp measurable_snd
  have hv := (d.measurable_effective hp).comp measurable_cylinderPoint
  have he := (d.meta'.pow_const (2 : ℕ)).div_const (2:ℝ)
  exact (((d.mb.mul (hm f.dy)).add (he.mul (hm f.dy.dy))).add
    (((hv.div_const _).mul (hm f.dx.dx)).add ((hv.div_const _).neg.mul (hm f.dx)))).add
      (((d.mrho.mul d.meta').mul hv.sqrt).mul (hm f.dx.dy))

namespace DensityLimit
variable (H : DensityLimit P pn p) (B : Bounds P D) (A : Target d)
  (hp : Measurable p) (hp₀ : ∀ z, 0 ≤ p z)

include H B A hp hp₀ in
theorem action_integrable (f : InteriorTest d) :
    Integrable (f.action p) (d.occupation p) := by
  obtain ⟨hv,hb,hy,hm⟩ := H.characteristics B A hp hp₀
  have h {u : Point → ℝ} (hu : Integrable u (d.occupation p)) (g : InteriorTest d) :
      Integrable (fun w => u w * g.φ w.2) (d.occupation p) :=
    hu.mul_bdd (g.φ.property.1.continuous.measurable.comp measurable_snd).aestronglyMeasurable
      (ae_of_all _ fun w => g.bounded.norm_coe_le_norm w.2)
  exact (((h hb f.dy).add (h (hy.div_const _) f.dy.dy)).add
    ((h (hv.div_const _) f.dx.dx).add (h (hv.div_const _).neg f.dx))).add (h hm f.dx.dy)

def contribution (p : Cylinder → ℝ) (f : InteriorTest d) (j : FluxKind) (z : Cylinder) :=
  (f.columns B A j).k (point z) * d.current p j z

include H in
theorem contribution_integrable (f : InteriorTest d) (j : FluxKind) :
    Integrable (contribution B A p f j) d.cylinder := by
  let k := f.columns B A j
  exact ((H.currents B j).bounded (k.k ∘ point) (k.measurable.comp measurable_point)
    (K := k.bound) (d.ae_domain.mono fun z hz => k.le _ hz)).1

include H hp in
theorem contribution_eq (f : InteriorTest d) :
    ∀ᵐ z ∂d.cylinder,
      contribution B A p f .physical z + contribution B A p f .calibrated z +
        contribution B A p f .mixed z = p z * f.action p (point z) := by
  obtain ⟨hx,hm⟩ := H.effective_fluxes B A hp
  filter_upwards [d.ae_domain,hx,hm] with z hz hx' hm'
  have ha : 0 ≤ d.a z.1 := A.amin_pos.le.trans (A.bounds _ hz.1 z.1.2).1
  have hy : 0 < d.eta (point z) := d.eta_pos _ hz.1 _ _ hz.2
  change d.a z.1 * d.calibrated p z = d.effective p z * p z at hx'
  rw [Model.mixedFlux,Model.priceFlux,Model.factorFlux,sqrt_mul ha,
    sqrt_mul (sq_nonneg _),sqrt_sq hy.le] at hm'
  change (d.b (point z) * f.dy.φ (point z).2 + d.eta (point z)^2 / 2 *
      f.dy.dy.φ (point z).2) * p z +
    (d.a z.1 / 2 * f.dx.dx.φ (point z).2 + -(d.a z.1 / 2) * f.dx.φ (point z).2) *
      d.calibrated p z +
    d.rho (point z) * d.eta (point z) * sqrt (d.a z.1) * f.dx.dy.φ (point z).2 *
      (sqrt (p z) * sqrt (d.calibrated p z)) = _
  unfold InteriorTest.action Model.cross Model.variance
  change _ = p z * (d.b (point z) * f.dy.φ (point z).2 +
    d.eta (point z)^2 / 2 * f.dy.dy.φ (point z).2 +
    (d.effective p z / 2 * f.dx.dx.φ (point z).2 + -(d.effective p z / 2) * f.dx.φ (point z).2) +
    d.rho (point z) * d.eta (point z) * sqrt (d.effective p z) * f.dx.dy.φ (point z).2)
  linear_combination
    (f.dx.dx.φ (point z).2 - f.dx.φ (point z).2) / 2 * hx' + f.dx.dy.φ (point z).2 * hm'


include H hp hp₀ in
theorem rhs_eq (μ : ProbabilityMeasure (ℝ × ℝ)) (f : InteriorTest d)
    {t : ℝ} (ht : t ∈ Icc 0 d.T) :
    f.rhs B A μ p t = f.value μ + ∫ w in Model.past t, f.action p w ∂d.occupation p := by
  let G := contribution B A p f
  have hi (j : FluxKind) : Integrable (G j) d.cylinder := H.contribution_integrable B A _ _
  have hs : Ioc 0 t ⊆ Icc 0 d.T := fun _ h => ⟨h.1.le,h.2.trans ht.2⟩
  have hh (j : FluxKind) := (d.total_integrable (hi j)).mono_set hs
  have hm : MeasurableSet (Model.past t) := measurable_fst measurableSet_Ioc
  apply congrArg (f.value μ + ·)
  change (∫ s in Ioc 0 t, d.total (G .physical) s + d.total (G .calibrated) s +
    d.total (G .mixed) s) = _
  rw [integral_add (f := fun s => d.total (G .physical) s + d.total (G .calibrated) s)
      ((hh .physical).add (hh .calibrated)) (hh .mixed),
    integral_add (hh .physical) (hh .calibrated)]
  rw [d.total_integral (hi .physical) ht,d.total_integral (hi .calibrated) ht,
    d.total_integral (hi .mixed) ht]
  rw [← integral_add (hi .physical).integrableOn (hi .calibrated).integrableOn,
    ← integral_add (f := fun z => G .physical z + G .calibrated z)
      ((hi .physical).add (hi .calibrated)).integrableOn (hi .mixed).integrableOn]
  rw [Model.occupation,setIntegral_map hm (f.action_measurable hp).aestronglyMeasurable
    measurable_point.aemeasurable,restrict_withDensity (measurable_point hm),
    integral_withDensity_ofReal _ _ hp.aemeasurable (ae_of_all _ hp₀)]
  exact integral_congr_ae (ae_restrict_of_ae (H.contribution_eq B A hp f))

end DensityLimit
end
end LSV.Interval
