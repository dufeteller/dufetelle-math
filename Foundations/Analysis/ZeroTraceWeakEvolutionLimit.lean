import Foundations.Analysis.ZeroTraceDualWeakLimit
import Foundations.Analysis.ZeroTraceEvolutionOperator
import Mathlib.Analysis.Normed.Module.Dual

/-! Identify the equation after passing to a weak zero-trace graph limit. -/

open Filter InnerProductSpace MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology RealInnerProductSpace NNReal

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace DufetelleMath.Analysis

variable {X ι : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  {T : ℝ} [SeparableSpace (Lp X 2 (volume.restrict (Ioc 0 T)))]

local notation "τ" => volume.restrict (Ioc 0 T)

/-- A bounded zero-trace sequence with converging evolution loads yields a
solution of the limiting equation and retains its limiting scalar state tests. -/
theorem exists_zeroTraceEvolution_preimage_with_weak_tests
    (J : X →L[ℝ] X →L[ℝ] ℝ)
    (A : ℝ → X →L[ℝ] X →L[ℝ] ℝ) (hA : AEStronglyMeasurable A τ)
    (B : ℝ≥0) (hB : ∀ᵐ t ∂τ, ‖A t‖ ≤ B)
    (g : ℕ → zeroTraceTimeGraph (μ := τ) J 0) {C : ℝ} (hC : ∀ n, ‖g n‖ ≤ C)
    (F : Lp (X →L[ℝ] ℝ) 2 τ)
    (hF : Tendsto (fun n => zeroTraceEvolutionOperator J A hA B hB (g n)) atTop (𝓝 F))
    (f : ι → X →L[ℝ] ℝ) (y : ι → Lp ℝ 2 τ)
    (h : ∀ i, Tendsto (fun n => (f i).compLpL 2 τ (g n).val.1) atTop (𝓝 (y i))) :
    ∃ G : zeroTraceTimeGraph (μ := τ) J 0, ‖G‖ ≤ C ∧
      zeroTraceEvolutionOperator J A hA B hB G = F ∧
      ∀ i, (f i).compLpL 2 τ G.val.1 = y i := by
  obtain ⟨G,hG,k,hk,hU,hW⟩ := exists_zeroTraceTimeGraph_dual_subseq_weak_of_norm_le J 0 g hC
  let E := zeroTraceEvolutionOperator J A hA B hB
  let M := lpOperatorFamily (p := 2) A hA B hB
  refine ⟨G,hG,?_,?_⟩
  · apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).2
    intro L
    have hWeak : Tendsto (fun n => L (E (g (k n)))) atTop (𝓝 (L (E G))) := by
      change Tendsto (fun n => L ((g (k n)).val.2+M (g (k n)).val.1)) atTop
        (𝓝 (L (G.val.2+M G.val.1)))
      simpa only [map_add,ContinuousLinearMap.comp_apply] using (hW L).add (hU (L.comp M))
    have hStrong : Tendsto (fun n => L (E (g (k n)))) atTop (𝓝 (L F)) :=
      L.continuous.continuousAt.tendsto.comp (hF.comp hk.tendsto_atTop)
    exact tendsto_nhds_unique hWeak hStrong
  · intro i
    let P := (f i).compLpL 2 τ
    let R : Lp ℝ 2 τ →L[ℝ] ℝ := innerSL ℝ (P G.val.1-y i)
    have hStrong : Tendsto (fun n => R (P (g (k n)).val.1)) atTop (𝓝 (R (y i))) :=
      R.continuous.continuousAt.tendsto.comp ((h i).comp hk.tendsto_atTop)
    have he : R (P G.val.1) = R (y i) := tendsto_nhds_unique (hU (R.comp P)) hStrong
    have hz : R (P G.val.1-y i) = 0 := by rw [map_sub,he,sub_self]
    change ⟪P G.val.1-y i,P G.val.1-y i⟫_ℝ = 0 at hz
    rw [real_inner_self_eq_norm_sq,sq_eq_zero_iff,norm_eq_zero] at hz
    exact sub_eq_zero.mp hz

end DufetelleMath.Analysis
