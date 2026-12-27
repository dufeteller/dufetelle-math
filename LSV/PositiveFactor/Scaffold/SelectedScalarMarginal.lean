/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.PositiveFactor.Scaffold.SelectedPathTightness
import LSV.Heston.Approximation.ScalarMarginal

/-! exterior occupation estimates from signed primitive moments. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace LSV.PositiveFactor.Scaffold
noncomputable section
open LSV.Heston LSV.HestonPreparation OriginalLSVCoefficientValues
variable {A : LocalVariance} {P : PositiveParameters}
private theorem approximation_scalar_link
    {A : LocalVariance} {P : PositiveParameters} {F : PositiveInput A P} {μ : ProbabilityMeasure (ℝ × ℝ)} {n : ℕ}
    (G : SelectedG0 (F.coefficients n) A.T_pos μ n) :
    ∃ Q : ProbabilityMeasure C(Icc (0 : ℝ) A.T, ℝ),
      ∃ W : Icc (0 : ℝ) A.T → C(Icc (0 : ℝ) A.T, ℝ) → ℝ,
        FiniteHorizonBrownian A.T A.T_pos.le (Q : Measure _) (scalarNaturalPathFiltration A.T) W ∧
        (F.coefficients n).IsScalarItoSolution A.T_pos.le
          (Q : Measure _) (scalarNaturalPathFiltration A.T) W id ∧
        HasScalarScoreDensityCurve (scalarPathMarginal A.T A.T_pos.le Q) A.a A.T ∧
        ∀ t : Icc (0 : ℝ) A.T,
          (G.curve.law t).map Prod.fst = scalarPathMarginal A.T A.T_pos.le Q t := by
  obtain ⟨Q, W, hW, hIto, hscore, hcal⟩ := G.conclusions.2.2.2.2.2
  refine ⟨Q, W, hW, hIto, hscore, ?_⟩
  intro t
  exact (congrArg (fun m : ProbabilityMeasure (ℝ × ℝ) => m.map Prod.fst)
    (G.sde.covarianceLaw.marginals t)).symm.trans (hcal t)

private theorem expectation_on_approximation
    {A : LocalVariance} {P : PositiveParameters} {F : PositiveInput A P} {μ : ProbabilityMeasure (ℝ × ℝ)} {n : ℕ}
    (G : SelectedG0 (F.coefficients n) A.T_pos μ n)
    (hpos : ∀ᵐ z ∂(μ : Measure (ℝ × ℝ)), 0 < z.2)
    (t : Icc (0 : ℝ) A.T) :
    Integrable Real.exp ((G.curve.law t).map Prod.fst : Measure ℝ) ∧
    (∫ x, Real.exp x ∂((G.curve.law t).map Prod.fst : Measure ℝ)) =
      ∫ w, Real.exp w.1 ∂(μ : Measure (ℝ × ℝ)) := by
  let t₀ : Icc (0 : ℝ) A.T := ⟨0, le_rfl, A.T_pos.le⟩
  let Q : ProbabilityMeasure C(Icc (0 : ℝ) A.T, ℝ × ℝ) :=
    G.sde.covarianceLaw.pathLaw
  have hm := G.conclusions.2.2.2.2.1
  have hmap (u : Icc (0 : ℝ) A.T) :
      ((G.curve.law u).map Prod.fst : Measure ℝ) =
        Measure.map (fun path : C(Icc (0 : ℝ) A.T, ℝ × ℝ) => (path u).1) (Q : Measure _) := by
    rw [← G.sde.covarianceLaw.marginals u]
    change ((planarPathMarginal A.T A.T_pos.le Q u).map Prod.fst : Measure ℝ) = _
    rw [planarPathMarginal_of_mem A.T A.T_pos.le Q u]
    change Measure.map Prod.fst (Measure.map (fun path : C(Icc (0 : ℝ) A.T, ℝ × ℝ) => path u)
      (Q : Measure _)) = _
    rw [Measure.map_map measurable_fst (ContinuousMap.measurable_eval _)]
    rfl
  have hm_eval (u : Icc (0 : ℝ) A.T) :
      Measurable (fun path : C(Icc (0 : ℝ) A.T, ℝ × ℝ) => (path u).1) :=
    measurable_fst.comp (ContinuousMap.measurable_eval _)
  have he (u : Icc (0 : ℝ) A.T) :
      (∫ x, Real.exp x ∂((G.curve.law u).map Prod.fst : Measure ℝ)) =
        ∫ path : C(Icc (0 : ℝ) A.T, ℝ × ℝ), Real.exp (path u).1 ∂(Q : Measure _) := by
    rw [hmap u, integral_map_of_stronglyMeasurable (hm_eval u) Real.continuous_exp.stronglyMeasurable]
  refine ⟨?_, ?_⟩
  · rw [hmap t]
    exact (integrable_map_measure Real.continuous_exp.aestronglyMeasurable
      (hm_eval t).aemeasurable).2 (hm.integrable t)
  have hconst := hm.setIntegral_eq (i := t₀) (j := t) (show t₀ ≤ t from t.2.1)
    MeasurableSet.univ
  simp only [setIntegral_univ] at hconst
  have hz : (G.curve.law t₀).map Prod.fst = μ.map Prod.fst :=
    (congrArg (fun m : ProbabilityMeasure (ℝ × ℝ) => m.map Prod.fst) G.curve.initial).trans
      ((initial_log_approximation μ hpos).price n)
  have hconst' :
      (∫ path : C(Icc (0 : ℝ) A.T, ℝ × ℝ), Real.exp (path t₀).1 ∂(Q : Measure _)) =
      ∫ path : C(Icc (0 : ℝ) A.T, ℝ × ℝ), Real.exp (path t).1 ∂(Q : Measure _) := hconst
  rw [he t, ← hconst', ← he t₀, hz]
  exact integral_map_of_stronglyMeasurable measurable_fst Real.continuous_exp.stronglyMeasurable

/-- All approximants have the same scalar Itô law at every time. Its
exponential expectation is computed directly from the first G0 witness. -/
theorem PositiveInput.selected_common_scalar_marginal
    (F : PositiveInput A P) (μ : ProbabilityMeasure (ℝ × ℝ)) (I : PositiveInitialData P μ)
    (hDer : ∀ n, (F.coefficients n).ClassicalSourceDerivatives) :
    let G := F.selected μ I hDer
    ∃ Q : ProbabilityMeasure C(Icc (0 : ℝ) A.T, ℝ),
      ∃ W : Icc (0 : ℝ) A.T → C(Icc (0 : ℝ) A.T, ℝ) → ℝ,
        FiniteHorizonBrownian A.T A.T_pos.le (Q : Measure _) (scalarNaturalPathFiltration A.T) W ∧
        (F.coefficients 0).IsScalarItoSolution A.T_pos.le
          (Q : Measure _) (scalarNaturalPathFiltration A.T) W id ∧
        HasScalarScoreDensityCurve (scalarPathMarginal A.T A.T_pos.le Q) A.a A.T ∧
        (∀ n (t : Icc (0 : ℝ) A.T),
          ((G n).curve.law t).map Prod.fst = scalarPathMarginal A.T A.T_pos.le Q t) ∧
        (∀ t : Icc (0 : ℝ) A.T,
          let q := scalarPathMarginal A.T A.T_pos.le Q t
          Integrable Real.exp (q : Measure ℝ) ∧
          (∫ x, Real.exp x ∂(q : Measure ℝ)) =
            ∫ z, Real.exp z.1 ∂(μ : Measure (ℝ × ℝ))) := by
  intro G
  obtain ⟨Q, W, hW, hIto, hscore, hcal⟩ := approximation_scalar_link (G 0)
  refine ⟨Q, W, hW, hIto, hscore, ?_, ?_⟩
  · intro n t
    obtain ⟨Qn, _, _, _, hscoren, hcaln⟩ := approximation_scalar_link (G n)
    let t₀ : Icc (0 : ℝ) A.T := ⟨0, le_rfl, A.T_pos.le⟩
    have hz (m : ℕ) : ((G m).curve.law t₀).map Prod.fst = μ.map Prod.fst :=
      (congrArg (fun q : ProbabilityMeasure (ℝ × ℝ) => q.map Prod.fst)
        (G m).curve.initial).trans ((initial_log_approximation μ I.factor_pos).price m)
    have hzero : scalarPathMarginal A.T A.T_pos.le Qn 0 =
        scalarPathMarginal A.T A.T_pos.le Q 0 :=
      (hcaln t₀).symm.trans ((hz n).trans ((hz 0).symm.trans (hcal t₀)))
    exact (hcaln t).trans
      (scalar_score_density_curve_unique _ _ A.a A.T A.amin A.amax
        A.T_pos.le A.amin_pos.le A.measurable_a A.bounds hscoren hscore hzero t t.2)
  · intro t
    simp only [← hcal t]
    exact expectation_on_approximation (G 0) I.factor_pos t

end
end LSV.PositiveFactor.Scaffold
