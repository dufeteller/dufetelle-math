import Foundations.Analysis.ZeroTraceEvolutionOperator

/-! Moving a known bounded spatial term to the source of an evolution. -/

open Filter MeasureTheory Set
open scoped ENNReal NNReal

set_option autoImplicit false
set_option maxHeartbeats 750000

namespace DufetelleMath.Analysis

noncomputable local instance evolutionSpatialFormNormedGroup (V : Type*)
    [NormedAddCommGroup V] [NormedSpace ℝ V] : NormedAddCommGroup (V →L[ℝ] V →L[ℝ] ℝ) :=
  @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ V (V →L[ℝ] ℝ)
    inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance (RingHom.id ℝ) inferInstance

/-- Adding a bounded form to the evolution adds its action on the state
as a Bochner dual source. The derivative coordinate stays the same. -/
theorem zeroTraceEvolutionOperator_add_spatial {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {T : ℝ}
    (J : V →L[ℝ] V →L[ℝ] ℝ) (A B : ℝ → V →L[ℝ] V →L[ℝ] ℝ)
    (hA : AEStronglyMeasurable A (volume.restrict (Ioc 0 T)))
    (hB : AEStronglyMeasurable B (volume.restrict (Ioc 0 T)))
    (C₀ C₁ : ℝ≥0) (hC₀ : ∀ᵐ t ∂volume.restrict (Ioc 0 T), ‖A t‖ ≤ C₀)
    (hC₁ : ∀ᵐ t ∂volume.restrict (Ioc 0 T), ‖B t‖ ≤ C₁)
    (g : zeroTraceTimeGraph (μ := volume.restrict (Ioc 0 T)) J 0) :
    let μ := volume.restrict (Ioc 0 T)
    let hC : ∀ᵐ t ∂μ, ‖A t+B t‖ ≤ (C₀+C₁ : ℝ≥0) := by
      filter_upwards [hC₀,hC₁] with t h₀ h₁
      change ‖A t+B t‖ ≤ (C₀ : ℝ)+(C₁ : ℝ)
      exact (norm_add_le (A t) (B t)).trans (add_le_add h₀ h₁)
    zeroTraceEvolutionOperator J (A+B) (hA.add hB) (C₀+C₁) hC g =
      zeroTraceEvolutionOperator J A hA C₀ hC₀ g+lpOperatorFamily (p := 2) B hB C₁ hC₁ g.val.1 := by
  intro μ hC
  let F := zeroTraceEvolutionOperator J A hA C₀ hC₀ g
  let G := lpOperatorFamily (p := 2) B hB C₁ hC₁ g.val.1
  apply Lp.ext
  filter_upwards [zeroTraceEvolutionOperator_ae J (A+B) (hA.add hB) (C₀+C₁) hC g,
    zeroTraceEvolutionOperator_ae J A hA C₀ hC₀ g, lpOperatorFamily_coe B hB C₁ hC₁ g.val.1,
    Lp.coeFn_add F G] with t hAB hF hG hSum
  change F t = _ at hF
  change G t = _ at hG
  rw [hAB,hSum]
  change g.val.2 t+(A t+B t) (g.val.1 t) = F t+G t
  rw [hF,hG,add_apply,add_assoc]

end DufetelleMath.Analysis
