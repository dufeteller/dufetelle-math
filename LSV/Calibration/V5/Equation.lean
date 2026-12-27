/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.Occupation

/-!
# The V5 nonlinear Fokker–Planck equation for every ambient test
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

namespace Tests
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
theorem action_tends (H : DensityLimit P pn p) (B : Bounds P D) (A : Target d)
    (hp : Measurable p) (h₀ : ∀ z, 0 ≤ p z) (t : ℝ) :
    Tendsto (fun n => ∫ w in Model.past t, d.action p (g n) w ∂d.scalarModel.occupation p) atTop
      (𝓝 (∫ w in Model.past t, d.action p f w ∂d.scalarModel.occupation p)) := by
  obtain ⟨hv,hb,hy,hm⟩ := H.characteristics B A hp h₀
  let m := (d.scalarModel.occupation p).restrict (Model.past t)
  have he := (weighted_component h (m := m) hb.integrableOn 2).add
    (weighted_component h (m := m) (hy.div_const 2).integrableOn 5)
  have hx := (weighted_component h (m := m) (hv.div_const 2).integrableOn 3).add
    (weighted_component h (m := m) (hv.div_const 2).neg.integrableOn 1)
  exact ((he.add hx).add (weighted_component h (m := m) hm.integrableOn 4)).2.2


end Tests

variable {μ : ProbabilityMeasure (ℝ × ℝ)} {Ω : Type*} [MeasurableSpace Ω]
  {Z : Coupling d μ Ω} {B : Bounds P D} {H : Target d} {Y : ScoreData B Z.Q}
  {φ : ℕ → smoothCompactTests}

/-- A calibrated plane equation, before the use of superposition. -/
structure Equation (H : Target d) (B : Bounds P D) (μ : ProbabilityMeasure (ℝ × ℝ))
    (Q : ℝ → ProbabilityMeasure ℝ) (p : Cylinder → ℝ)
    (ν : ℝ → ProbabilityMeasure (ℝ × ℝ)) : Prop where
  continuous : ContinuousOn ν (Icc 0 d.T)
  start : ν 0 = μ
  lives : ∀ t, d.Lives (ν t)
  price : ∀ t ∈ Icc 0 d.T, (ν t).map Prod.fst = Q t
  measurable : Measurable p
  nonnegative : ∀ z, 0 ≤ p z
  slices : ∀ᵐ t ∂d.scalarModel.clock, (ν t : Measure (ℝ × ℝ)) = d.scalarModel.sliceLaw p t
  limit : ∃ pn, DensityLimit P pn p
  balance : ∀ (f : smoothCompactTests) (t : ℝ), t ∈ Icc 0 d.T →
    Tests.value f (ν t) = Tests.value f μ +
      ∫ w in Model.past t, d.action p f w ∂d.scalarModel.occupation p

theorem Sequence.Limit.equation {F : Sequence H Y φ} (R : F.Limit) (hφ : Tests.Core φ) :
    Equation H B μ Z.Q R.p R.ν := by
  refine ⟨R.continuous,R.start,R.lives,R.price,R.measurable,R.nonnegative,R.slices,
    ⟨_,R.density⟩,?_⟩
  intro f t ht
  obtain ⟨r,hr⟩ := hφ f
  have ha := Tests.action_tends hr R.density B H R.measurable R.nonnegative t
  have he (n : ℕ) := (R.core_equation (r n) ht).trans
    (R.density.rhs_eq B H R.measurable R.nonnegative μ (φ (r n)) ht)
  exact tendsto_nhds_unique ((Tests.value_tends hr (R.ν t)).congr'
    (Eventually.of_forall he)) ((Tests.value_tends hr μ).add ha)

theorem equation_exists (H : Target d) (Y : ScoreData B Z.Q) (hμ : P.Initial μ)
    (eq : PriceEquation d.a d.T Z.Q) :
    ∃ (p : Cylinder → ℝ) (ν : ℝ → ProbabilityMeasure (ℝ × ℝ)), Equation H B μ Z.Q p ν := by
  obtain ⟨φ,hφ⟩ := Tests.exists_core
  obtain ⟨F⟩ := sequence_exists H Y hμ eq φ
  obtain ⟨R⟩ := F.limit_exists hφ
  exact ⟨_,_,R.equation hφ⟩

end
end LSV.Calibration.V5
