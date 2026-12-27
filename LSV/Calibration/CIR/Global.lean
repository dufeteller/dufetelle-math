/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.Uniform
import LSV.Calibration.CIR.LocalExistence
import LSV.Calibration.CIR.Energy

/-!
# Full-horizon evolution of the corrected moments under both entropies
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5 (boundedTest)
namespace Scheme
variable {ι Ω : Type} [Fintype ι] [MeasurableSpace Ω] {μ : ProbabilityMeasure (ℝ × ℝ)}
  (J : Scheme ι Ω μ)

def boundVec (i : ι) := Stage.envelope J.A.P J.D (J.A.test i)

theorem field_bound (s : J.State) : ‖J.field s‖ ≤ ‖J.boundVec‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_
  have he := norm_integral_le_of_norm_le_const (μ := (J.Z.Q s.1 : Measure ℝ))
    (f := fun x => J.A.generator J.D J.m (J.A.test i) (s.1,J.θ s,x))
    (ae_of_all _ fun x => J.A.generator_bound J.D J.m (J.A.test i) (s.1,J.θ s,x))
  simp only [probReal_univ,mul_one] at he
  exact he.trans ((le_abs_self _).trans (norm_le_pi_norm J.boundVec i))

theorem global_evolution :
    ∃ u : ℝ → ι → ℝ, Continuous u ∧ u 0 = J.A.initial μ ∧ J.Solves u J.D.T := by
  have hb (t : ℝ) (v : ι → ℝ) : ‖J.rate t v‖ ≤ ‖J.boundVec‖ := by
    unfold rate
    split
    · exact J.field_bound _
    rw [norm_zero]
    exact norm_nonneg _
  have hi (u : ℝ → ι → ℝ) (hu : Continuous u) :
      IntegrableOn (fun s => J.rate s (u s)) (Icc 0 J.D.T) := by
    have hm : Measurable (fun s : J.D.Time => J.field (s,u s)) :=
      J.measurable.comp (measurable_id.prodMk (hu.comp continuous_subtype_val).measurable)
    have hm' : Measurable (fun s => J.rate s (u s)) :=
      hm.dite (measurable_const (a := (0 : ι → ℝ))) measurableSet_Ioc
    exact Integrable.of_bound hm'.aestronglyMeasurable _ (ae_of_all _ fun _ => hb _ _)
  have hc (t : ℝ) (ht : t ∈ Ioc 0 J.D.T) : Continuous (J.rate t) := by
    change Continuous (fun v => J.rate t v)
    simp only [rate,ht,dite_true]
    exact J.continuous_at ⟨t,ht⟩
  exact V5.bounded_evolution J.D.pos.le (J.A.initial μ) J.rate (norm_nonneg _) hb hi hc

theorem global_solution (hμ : J.A.U.Initial μ) :
    ∃ u : ℝ → ι → ℝ, Continuous u ∧ u 0 = J.A.initial μ ∧ J.Solves u J.D.T ∧
      ∀ δ : ℝ, 0 < δ → ∃ η : ℝ, 0 < η ∧ ∀ t : J.D.Time, t.val ≤ η →
        J.energy u t ≤ (∫ z, J.A.U.U z.2 ∂(μ : Measure (ℝ × ℝ))) + δ := by
  obtain ⟨u,hu,h₀,he⟩ := J.global_evolution
  exact ⟨u,hu,h₀,he,fun _ hδ => J.entry hu h₀ hμ hδ⟩

end Scheme

/-- At every rank the corrected equations have a solution on the whole
horizon. The bound from compact support is test dependent. This statement
does not assert a rank-uniform dissipation bound. -/
theorem finite_rank_global (D : Market) (P : Parameters) (μ : ProbabilityMeasure (ℝ × ℝ)) :
    ∃ Z : V5.Coupling (D.data P) μ (V5.PriceSpace (D.data P)),
    V5.PriceEquation D.a D.T Z.Q ∧
    ∀ (ι : Type) [Fintype ι] (φ : ι → smoothCompactTests)
      (U : Potential), U.Initial μ → ∀ (m : ℕ) (hm : 0 < m) (ε : ℝ) (hε : 0 < ε),
      let A : Stage ι := ⟨P,U,φ⟩
      let J : Scheme ι _ μ := ⟨A,D,m,hm,ε,hε,Z⟩
      ∃ u : ℝ → ι → ℝ, Continuous u ∧ u 0 = A.initial μ ∧
        J.Solves u D.T ∧ ∀ δ : ℝ, 0 < δ → ∃ η : ℝ, 0 < η ∧
          ∀ t : D.Time, t.val ≤ η →
          J.energy u t ≤ (∫ z, U.U z.2 ∂(μ : Measure (ℝ × ℝ))) + δ := by
  obtain ⟨Z,hZ⟩ := (D.target P).coupling μ
  refine ⟨Z,hZ,?_⟩
  intro ι _ φ U hμ m hm ε hε A J
  exact J.global_solution hμ

end
end LSV.Calibration.CIR
