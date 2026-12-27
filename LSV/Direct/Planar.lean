/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Direct.Curve
import LSV.Interval.PlanarExistence

/-!
# From a countable core to all compact tests of the ambient plane

The generator is identified directly on the full core using the three
weighted currents. No cutoff at either factor endpoint occurs here.
-/

/-! ## The full generator under the occupation measure -/

open MeasureTheory Set Real Filter
open scoped Topology
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

variable {d : Model} {P : Potential d} {D : Directions d}
  {p : Cylinder → ℝ} {pn : ℕ → Cylinder → ℝ}

def PlaneTest.action (f : PlaneTest d) (p : Cylinder → ℝ) (w : Point) :=
  d.b w * f.dy.φ w.2 + (d.eta w)^2 / 2 * f.dy.dy.φ w.2 +
    (d.variance p w / 2 * f.dx.dx.φ w.2 + (-(d.variance p w / 2)) * f.dx.φ w.2) +
    d.cross p w * f.dx.dy.φ w.2

theorem PlaneTest.action_measurable (f : PlaneTest d) (hp : Measurable p) :
    Measurable (f.action p) := by
  have hm (g : PlaneTest d) : Measurable (fun w : Point => g.φ w.2) :=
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
theorem plane_action_integrable (f : PlaneTest d) :
    Integrable (f.action p) (d.occupation p) := by
  obtain ⟨hv,hb,hy,hm⟩ := H.characteristics B A hp hp₀
  have h {u : Point → ℝ} (hu : Integrable u (d.occupation p)) (g : PlaneTest d) :
      Integrable (fun w => u w * g.φ w.2) (d.occupation p) :=
    hu.mul_bdd (g.φ.property.1.continuous.measurable.comp measurable_snd).aestronglyMeasurable
      (ae_of_all _ fun w => g.bounded.norm_coe_le_norm w.2)
  exact (((h hb f.dy).add (h (hy.div_const _) f.dy.dy)).add
    ((h (hv.div_const _) f.dx.dx).add (h (hv.div_const _).neg f.dx))).add (h hm f.dx.dy)

include H B A hp in
theorem plane_contribution_eq (f : PlaneTest d) :
    ∀ᵐ z ∂d.cylinder,
      f.contribution p .physical z + f.contribution p .calibrated z +
        f.contribution p .mixed z = p z * f.action p (point z) := by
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
  unfold PlaneTest.action Model.cross Model.variance
  change _ = p z * (d.b (point z) * f.dy.φ (point z).2 +
    d.eta (point z)^2 / 2 * f.dy.dy.φ (point z).2 +
    (d.effective p z / 2 * f.dx.dx.φ (point z).2 + -(d.effective p z / 2) * f.dx.φ (point z).2) +
    d.rho (point z) * d.eta (point z) * sqrt (d.effective p z) * f.dx.dy.φ (point z).2)
  linear_combination
    (f.dx.dx.φ (point z).2 - f.dx.φ (point z).2) / 2 * hx' + f.dx.dy.φ (point z).2 * hm'

include H B A hp hp₀ in
theorem plane_rhs_eq (μ : ProbabilityMeasure (ℝ × ℝ)) (f : PlaneTest d)
    {t : ℝ} (ht : t ∈ Icc 0 d.T) :
    f.rhs B A μ p t = f.value μ + ∫ w in Model.past t, f.action p w ∂d.occupation p := by
  let G := f.contribution p
  have hi (j : FluxKind) : Integrable (G j) d.cylinder := (H.plane_strong B A f j).1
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
  exact integral_congr_ae (ae_restrict_of_ae (H.plane_contribution_eq B A hp f))

end DensityLimit
end
end LSV.Interval

/-! ## Extending from the countable core -/

open MeasureTheory Set Real Filter
open scoped Topology
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

variable {d : Model} {P : Potential d} {D : Directions d}
  {p : Cylinder → ℝ} {pn : ℕ → Cylinder → ℝ}

namespace PlaneTest

private def Converges (m : Measure Point) (u : ℕ → Point → ℝ) (v : Point → ℝ) : Prop :=
  (∀ n, Integrable (u n) m) ∧ Integrable v m ∧
    Tendsto (fun n => ∫ w, u n w ∂m) atTop (𝓝 (∫ w, v w ∂m))

private theorem Converges.add {m : Measure Point} {u u' : ℕ → Point → ℝ} {v v' : Point → ℝ}
    (h : Converges m u v) (h' : Converges m u' v') :
    Converges m (fun n w => u n w + u' n w) (fun w => v w + v' w) := by
  refine ⟨fun n => (h.1 n).add (h'.1 n),h.2.1.add h'.2.1,?_⟩
  rw [integral_add h.2.1 h'.2.1]
  exact (h.2.2.add h'.2.2).congr' (Eventually.of_forall fun n =>
    (integral_add (h.1 n) (h'.1 n)).symm)

variable {f : PlaneTest d} {g : ℕ → PlaneTest d}
  (h : Tendsto (fun n => (g n).jet) atTop (𝓝 f.jet))

include h in
private theorem weighted_component {m : Measure Point} {c : Point → ℝ}
    (hc : Integrable c m) (i : Fin 6) :
    Converges m (fun n w => c w * ((g n).component i).φ w.2)
      (fun w => c w * (f.component i).φ w.2) := by
  have hi (a : PlaneTest d) : Integrable (fun w => c w * a.φ w.2) m :=
    hc.mul_bdd (a.φ.property.1.continuous.measurable.comp measurable_snd).aestronglyMeasurable
      (ae_of_all _ fun w => a.bounded.norm_coe_le_norm w.2)
  obtain ⟨C,hC⟩ := component_bound h i
  refine ⟨fun n => hi _,hi _,tendsto_integral_of_dominated_convergence (fun w => ‖c w‖*C)
    (fun n => (hi _).aestronglyMeasurable) (hc.norm.mul_const C)
    (fun n => ae_of_all _ fun w => ?_) (ae_of_all _ fun w =>
      (component_tends h i w.2).const_mul (c w))⟩
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hC n _) (norm_nonneg _)

include h in
theorem action_tends (H : DensityLimit P pn p) (B : Bounds P D) (A : Target d)
    (hp : Measurable p) (h₀ : ∀ z, 0 ≤ p z) (t : ℝ) :
    Tendsto (fun n => ∫ w in Model.past t, (g n).action p w ∂d.occupation p) atTop
      (𝓝 (∫ w in Model.past t, f.action p w ∂d.occupation p)) := by
  obtain ⟨hv,hb,hy,hm⟩ := H.characteristics B A hp h₀
  let m := (d.occupation p).restrict (Model.past t)
  have he := (weighted_component h (m := m) hb.integrableOn 2).add
    (weighted_component h (m := m) (hy.div_const 2).integrableOn 5)
  have hx := (weighted_component h (m := m) (hv.div_const 2).integrableOn 3).add
    (weighted_component h (m := m) (hv.div_const 2).neg.integrableOn 1)
  exact ((he.add hx).add (weighted_component h (m := m) hm.integrableOn 4)).2.2

theorem Core.extend {φ : ℕ → PlaneTest d} (hφ : Core φ)
    (H : DensityLimit P pn p) (B : Bounds P D) (A : Target d)
    (hp : Measurable p) (h₀ : ∀ z, 0 ≤ p z) (μ ν : ProbabilityMeasure (ℝ × ℝ))
    {t : ℝ} (ht : t ∈ Icc 0 d.T) (he : ∀ i, (φ i).value ν = (φ i).rhs B A μ p t)
    (f : PlaneTest d) :
    f.value ν = f.value μ + ∫ w in Model.past t, f.action p w ∂d.occupation p := by
  obtain ⟨r,hr⟩ := hφ f
  refine tendsto_nhds_unique ((value_tends hr ν).congr' ?_)
    ((value_tends hr μ).add (action_tends hr H B A hp h₀ t))
  exact Eventually.of_forall fun n => (he (r n)).trans (H.plane_rhs_eq B A hp h₀ μ (φ (r n)) ht)

end PlaneTest
end
end LSV.Interval
