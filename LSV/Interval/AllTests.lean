/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.OccupationGenerator

/-!
# Extension from the countable core to all interior tests

The convergence is against the same finite occupation measure. Each
derivative is paired with an integrable entry of the generator, including
the off-diagonal entry with its original sign.
-/

open MeasureTheory Set Real Filter
open scoped Topology
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

variable {d : Model} {P : Potential d} {D : Directions d}
  {p : Cylinder → ℝ} {pn : ℕ → Cylinder → ℝ}

namespace InteriorTest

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

variable {f : InteriorTest d} {g : ℕ → InteriorTest d}
  (h : Tendsto (fun n => (g n).jet) atTop (𝓝 f.jet))

include h in
private theorem weighted_component {m : Measure Point} {c : Point → ℝ}
    (hc : Integrable c m) (i : Fin 6) :
    Converges m (fun n w => c w * ((g n).component i).φ w.2)
      (fun w => c w * (f.component i).φ w.2) := by
  have hi (a : InteriorTest d) : Integrable (fun w => c w * a.φ w.2) m :=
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

theorem Core.extend {φ : ℕ → InteriorTest d} (hφ : Core φ)
    (H : DensityLimit P pn p) (B : Bounds P D) (A : Target d)
    (hp : Measurable p) (h₀ : ∀ z, 0 ≤ p z) (μ ν : ProbabilityMeasure (ℝ × ℝ))
    {t : ℝ} (ht : t ∈ Icc 0 d.T) (he : ∀ i, (φ i).value ν = (φ i).rhs B A μ p t)
    (f : InteriorTest d) :
    f.value ν = f.value μ + ∫ w in Model.past t, f.action p w ∂d.occupation p := by
  obtain ⟨r,hr⟩ := hφ f
  refine tendsto_nhds_unique ((value_tends hr ν).congr' ?_)
    ((value_tends hr μ).add (action_tends hr H B A hp h₀ t))
  exact Eventually.of_forall fun n => (he (r n)).trans (H.rhs_eq B A hp h₀ μ (φ (r n)) ht)

end InteriorTest
end
end LSV.Interval
