/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.Occupation

/-!
# The integrated nonlinear Fokker–Planck equation for all ambient tests, including the boundary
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

open LSV.Interval (Strong point measurable_point)

namespace Limit
variable {F} (L : F.Limit)


open LSV.Interval (Point)
open V5 (boundedTest)
open V5.Tests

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

variable {f : smoothCompactTests} {g : ℕ → smoothCompactTests}
  (h : Tendsto (fun n => jet (g n)) atTop (𝓝 (jet f)))

include h in
private theorem weighted_component {m : Measure Point} {c : Point → ℝ}
    (hc : Integrable c m) (i : Fin 6) :
    Converges m (fun n w => c w * component (g n) i w.2)
      (fun w => c w * component f i w.2) := by
  have hi (a : smoothCompactTests) : Integrable (fun w => c w * a w.2) m :=
    hc.mul_bdd (a.property.1.continuous.measurable.comp measurable_snd).aestronglyMeasurable
      (ae_of_all _ fun w => (boundedTest a).norm_coe_le_norm w.2)
  obtain ⟨C,hC⟩ := component_bound h i
  refine ⟨fun n => hi _,hi _,tendsto_integral_of_dominated_convergence (fun w => ‖c w‖*C)
    (fun n => (hi _).aestronglyMeasurable) (hc.norm.mul_const C)
    (fun n => ae_of_all _ fun w => ?_) (ae_of_all _ fun w =>
      (component_tends h i w.2).const_mul (c w))⟩
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hC n _) (norm_nonneg _)


include h in
theorem action_tends (t : ℝ) :
    Tendsto (fun n => ∫ w in Model.past t, Physical.action D P L.p (g n) w ∂(D.model P).occupation L.p) atTop
      (𝓝 (∫ w in Model.past t, Physical.action D P L.p f w ∂(D.model P).occupation L.p)) := by
  obtain ⟨hv,hb,hy,hm⟩ := L.characteristics
  let m := ((D.model P).occupation L.p).restrict (Model.past t)
  have he := (weighted_component h (m := m) hb.integrableOn 2).add
    (weighted_component h (m := m) (hy.div_const 2).integrableOn 5)
  have hx := (weighted_component h (m := m) (hv.div_const 2).integrableOn 3).add
    (weighted_component h (m := m) (hv.div_const 2).neg.integrableOn 1)
  exact ((he.add hx).add (weighted_component h (m := m) hm.integrableOn 4)).2.2



theorem balance (hφ : Core φ) (f : smoothCompactTests) {t : ℝ} (ht : t ∈ Icc 0 D.T) :
    value f (L.ν t) = value f μ +
      ∫ w in Model.past t, Physical.action D P L.p f w ∂(D.model P).occupation L.p := by
  obtain ⟨r,hr⟩ := hφ f
  have ha := L.action_tends hr t
  have he (n : ℕ) := (L.core_equation (r n) ht).trans (L.rhs_eq (φ (r n)) ht)
  exact tendsto_nhds_unique ((value_tends hr (L.ν t)).congr'
    (Eventually.of_forall he)) ((value_tends hr μ).add ha)

end Limit

end Sequence

end
end LSV.Calibration.CIR
