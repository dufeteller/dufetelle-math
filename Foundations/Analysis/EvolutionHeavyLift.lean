import Foundations.Analysis.EvolutionAddSpatialSource
import Foundations.Analysis.EvolutionDenseTestTransfer

/-! Solve the heavier local equation after moving a known term to its source. -/

open Filter MeasureTheory Set
open scoped ENNReal NNReal

set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace DufetelleMath.Analysis

noncomputable local instance heavyLiftFormNormedGroup (V : Type*)
    [NormedAddCommGroup V] [NormedSpace ℝ V] : NormedAddCommGroup (V →L[ℝ] V →L[ℝ] ℝ) :=
  @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ V (V →L[ℝ] ℝ)
    inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance (RingHom.id ℝ) inferInstance

/-- Solve the heavier local equation with a known lower-order source.
The dense-test identities identify its restricted state with the solution
of the original lighter equation. -/
theorem exists_heavyEvolution_of_local_and_rank_sources {V U : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup U] [NormedSpace ℝ U]
    {T : ℝ} (Q : U →L[ℝ] V) (J : V →L[ℝ] V →L[ℝ] ℝ) (K : U →L[ℝ] U →L[ℝ] ℝ)
    (A R : ℝ → V →L[ℝ] V →L[ℝ] ℝ) (B : ℝ → U →L[ℝ] U →L[ℝ] ℝ) :
    let μ := volume.restrict (Ioc 0 T)
    ∀ (hA : AEStronglyMeasurable A μ) (hR : AEStronglyMeasurable R μ) (hB : AEStronglyMeasurable B μ)
      (C₀ Cᵣ C₁ : ℝ≥0)
      (hC₀ : ∀ᵐ t ∂μ, ‖A t‖ ≤ C₀) (hCᵣ : ∀ᵐ t ∂μ, ‖R t‖ ≤ Cᵣ) (hC₁ : ∀ᵐ t ∂μ, ‖B t‖ ≤ C₁),
    let hCL : ∀ᵐ t ∂μ, ‖(A+R) t‖ ≤ (C₀+Cᵣ : ℝ≥0) := by
      filter_upwards [hC₀,hCᵣ] with t h₀ hᵣ
      change ‖A t+R t‖ ≤ (C₀ : ℝ)+(Cᵣ : ℝ)
      exact (norm_add_le (A t) (R t)).trans (add_le_add h₀ hᵣ)
    ∀ (g₀ : zeroTraceTimeGraph (μ := μ) J 0)
      (F₀ : Lp (V →L[ℝ] ℝ) 2 μ) (F₁ : Lp (U →L[ℝ] ℝ) 2 μ)
      (_h₀ : zeroTraceEvolutionOperator J A hA C₀ hC₀ g₀ = F₀)
      (E₁ : zeroTraceTimeGraph (μ := μ) K 0 ≃L[ℝ] Lp (U →L[ℝ] ℝ) 2 μ)
      (_hE₁ : E₁.toContinuousLinearMap = zeroTraceEvolutionOperator K B hB C₁ hC₁)
      (_hInj : Function.Injective (zeroTraceEvolutionOperator J (A+R) (hA.add hR) (C₀+Cᵣ) hCL))
      (v : ℕ → V) (z : ℕ → U) (_hv : DenseRange v)
      (_hMass : ∀ n x, J (Q x) (v n) = K x (z n))
      (_hForm : ∀ n, ∀ᵐ t ∂μ, ∀ x, (A t+R t) (Q x) (v n) = B t x (z n)),
    let F := F₀+lpOperatorFamily (p := 2) R hR Cᵣ hCᵣ g₀.val.1
    (∀ n, ∀ᵐ t ∂μ, F t (v n) = F₁ t (z n)) →
    ∃ g₁ : zeroTraceTimeGraph (μ := μ) K 0,
      zeroTraceEvolutionOperator K B hB C₁ hC₁ g₁ = F₁ ∧
      Q.compLpL 2 μ g₁.val.1 = g₀.val.1 ∧ ‖g₁‖ ≤ ‖E₁.symm.toContinuousLinearMap‖*‖F₁‖ := by
  intro μ hA hR hB C₀ Cᵣ C₁ hC₀ hCᵣ hC₁ hCL g₀ F₀ F₁ h₀ E₁ hE₁ hInj v z hv hMass hForm F hSrc
  let g₁ := E₁.symm F₁
  have hg₁ : zeroTraceEvolutionOperator K B hB C₁ hC₁ g₁ = F₁ := by
    rw [← hE₁]
    exact E₁.apply_symm_apply F₁
  have hg₀ : zeroTraceEvolutionOperator J (A+R) (hA.add hR) (C₀+Cᵣ) hCL g₀ = F := by
    have h := zeroTraceEvolutionOperator_add_spatial J A R hA hR C₀ Cᵣ hC₀ hCᵣ g₀
    dsimp only at h
    rw [h₀] at h
    exact h
  have hExist := exists_zeroTraceEvolutionOperator_of_transferred_tests Q J K (A+R) B
    (hA.add hR) hB (C₀+Cᵣ) C₁ hCL hC₁ g₁ F F₁ hg₁ v z hv hMass hForm hSrc
  let g := hExist.choose
  have hOp : zeroTraceEvolutionOperator J (A+R) (hA.add hR) (C₀+Cᵣ) hCL g = F := hExist.choose_spec.1
  have hValue : g.val.1 = Q.compLpL 2 μ g₁.val.1 := hExist.choose_spec.2
  have he : g = g₀ := hInj (hOp.trans hg₀.symm)
  refine ⟨g₁,hg₁,hValue.symm.trans (congrArg (fun x => x.val.1) he),?_⟩
  exact E₁.symm.toContinuousLinearMap.le_opNorm F₁

end DufetelleMath.Analysis
