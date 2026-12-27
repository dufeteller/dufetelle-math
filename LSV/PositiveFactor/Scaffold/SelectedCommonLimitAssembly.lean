/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.PositiveFactor.Scaffold.SelectedOccupationBudgets
import LSV.PositiveFactor.Scaffold.SelectedDensityCompactness
import LSV.PositiveFactor.Scaffold.SelectedScalarMarginal

/-! one outer extraction on the actual selected G0 family.
The estimates are stated in terms of the selected periodic densities. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology ContDiff BoundedContinuousFunction
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace LSV.PositiveFactor.Scaffold
noncomputable section
open LSV.Heston LSV.HestonPreparation OriginalLSVCoefficientValues
variable {A : LocalVariance} {P : PositiveParameters}
/-- The selected common law retains the scalar Itô witness, all-time
calibration and the expected price, on the very subsequence of the density. -/
theorem PositiveInput.selected_common_limit_of_entropy
    (F : PositiveInput A P) (μ : ProbabilityMeasure (ℝ × ℝ))
    (I : PositiveInitialData P μ) (hDer : ∀ n, (F.coefficients n).ClassicalSourceDerivatives)
    (H₀ : ℝ) (hH₀ : 0 ≤ H₀)
    (hHprim : ∀ n : ℕ,
      (∫ w, positiveLogEntropyH (F.coefficients n) (hDer n) w * (F.selected μ I hDer n).curve.density w
        ∂(compactTimeMeasure A.T).prod (volume : Measure (ℝ×ℝ))) ≤ H₀)
    (hXzero : ∀ n w, (hDer n).ellX w = 0)
    :
    let G := F.selected μ I hDer
    let Qn := fun n => positiveSelectedPathLaw (G n)
    let pn := fun n => (G n).curve.density
    ∃ Q : ProbabilityMeasure C(Icc (0 : ℝ) A.T, ℝ),
      ∃ W : Icc (0 : ℝ) A.T → C(Icc (0 : ℝ) A.T, ℝ) → ℝ,
        let q := fun t : Icc (0 : ℝ) A.T => scalarPathMarginal A.T A.T_pos.le Q t
        FiniteHorizonBrownian A.T A.T_pos.le (Q : Measure _) (scalarNaturalPathFiltration A.T) W ∧
        (F.coefficients 0).IsScalarItoSolution A.T_pos.le (Q : Measure _) (scalarNaturalPathFiltration A.T) W id ∧
        HasScalarScoreDensityCurve (scalarPathMarginal A.T A.T_pos.le Q) A.a A.T ∧
        (∀ t, Integrable Real.exp (q t : Measure ℝ) ∧
          (∫ x, Real.exp x ∂(q t : Measure ℝ)) = ∫ z,Real.exp z.1 ∂(μ : Measure (ℝ×ℝ))) ∧
        Nonempty (PositiveCommonLimit A.T A.T_pos Qn pn (logInitialLaw μ) q) := by
  intro G Qn pn
  obtain ⟨Q,W,hW,hIto,hscore,hcal,hexp⟩ := F.selected_common_scalar_marginal μ I hDer
  refine ⟨Q,W,hW,hIto,hscore,hexp,?_⟩
  have ht := F.selected_tight μ I hDer
  have hm : PositiveLocalMollificationBudget A.T pn := by
    intro δ hδ hδT χ hχ hcχ
    exact F.selected_uniform_local_mollification_error μ I hDer H₀ hH₀ hHprim hXzero δ hδ hδT χ hχ hcχ
  have hinit : Tendsto (fun n => (Qn n).map (fun u => u ⟨0,le_rfl,A.T_pos.le⟩))
      atTop (𝓝 (logInitialLaw μ)) := by
    have he (n : ℕ) : (Qn n).map (fun u => u ⟨0,le_rfl,A.T_pos.le⟩) = clippedInitialLaw μ n :=
      (G n).sde.covarianceLaw.initial
    simp_rw [he]
    exact (initial_log_approximation μ I.factor_pos).narrow
  have hmarg (n : ℕ) (t : Icc (0 : ℝ) A.T) :
      planarPathMarginal A.T A.T_pos.le (Qn n) t = (G n).curve.law t :=
    (G n).sde.covarianceLaw.marginals t
  apply positive_common_limit A.T A.T_pos Qn pn (logInitialLaw μ)
    (fun t => scalarPathMarginal A.T A.T_pos.le Q t) ht hinit
    (fun n => (G n).curve.measurable) (fun n => (G n).curve.nonnegative)
    (fun n => (G n).curve.integrable) (fun n => (G n).curve.unit_slices)
  · intro n
    filter_upwards [(G n).curve.density_slices,
      ae_restrict_mem (μ := volume) (measurableSet_Icc (a := 0) (b := A.T))] with t ht hT
    rw [hmarg n ⟨t,hT⟩]
    exact ht
  · intro n t
    rw [hmarg n t]
    exact hcal n t
  · exact hm

end
end LSV.PositiveFactor.Scaffold
