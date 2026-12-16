import Foundations.Analysis.ZeroTraceWeakEvolutionLimit
import Foundations.Analysis.ZeroTraceSpatialDerivative
import Foundations.Analysis.BochnerPointwiseOperatorLimit

/-! From bounded spatial graph differences to a zero-trace weak derivative. -/

open Filter InnerProductSpace MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology RealInnerProductSpace NNReal

set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace DufetelleMath.Analysis

variable {X ι : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  {T : ℝ} [SeparableSpace (Lp X 2 (volume.restrict (Ioc 0 T)))]

local notation "τ" => volume.restrict (Ioc 0 T)

/-- When the loads of the spatial difference quotients converge strongly,
their weak graph limit solves the differentiated zero-trace evolution. -/
theorem exists_zeroTraceEvolution_spatialDerivative_of_loadLimit
    (J : X →L[ℝ] X →L[ℝ] ℝ)
    (A : ℝ → X →L[ℝ] X →L[ℝ] ℝ) (hA : AEStronglyMeasurable A τ)
    (B : ℝ≥0) (hB : ∀ᵐ t ∂τ, ‖A t‖ ≤ B) (F : Lp (X →L[ℝ] ℝ) 2 τ)
    (g : zeroTraceTimeGraph (μ := τ) J 0)
    (P : ℝ → X →L[ℝ] X) (Q : ℝ → (X →L[ℝ] ℝ) →L[ℝ] (X →L[ℝ] ℝ))
    (hJ : ∀ d, J.comp (P d) = (Q d).comp J) {C : ℝ}
    (hG : ∀ᶠ d in 𝓝[>] (0 : ℝ), ‖zeroTraceTimeGraphMap (μ := τ) J J 0 (P d) (Q d) (hJ d) g-g‖ ≤ C*d)
    (hF : let E := zeroTraceEvolutionOperator J A hA B hB
      Tendsto (fun d : ℝ => d⁻¹ • (E (zeroTraceTimeGraphMap (μ := τ) J J 0 (P d) (Q d) (hJ d) g)-E g))
        (𝓝[>] 0) (𝓝 F))
    (f f' : ι → X →L[ℝ] ℝ)
    (hTest : ∀ i x, Tendsto (fun d : ℝ => f i (d⁻¹ • (P d x-x))) (𝓝[>] 0) (𝓝 (f' i x))) :
    ∃ G : zeroTraceTimeGraph (μ := τ) J 0, ‖G‖ ≤ C ∧
      zeroTraceEvolutionOperator J A hA B hB G = F ∧
      ∀ i, (f i).compLpL 2 τ G.val.1 = (f' i).compLpL 2 τ g.val.1 := by
  let ε (n : ℕ) : ℝ := 1/((n : ℝ)+1)
  have hε (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  have hε₀ : Tendsto ε atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2
    ⟨tendsto_one_div_add_atTop_nhds_zero_nat,Eventually.of_forall hε⟩
  obtain ⟨n₀,h₀⟩ := eventually_atTop.1 (hε₀.eventually hG)
  let d (n : ℕ) := ε (n+n₀)
  let G (n : ℕ) := zeroTraceTimeGraphMap (μ := τ) J J 0 (P (d n)) (Q (d n)) (hJ (d n)) g
  let W (n : ℕ) := (d n)⁻¹ • (G n-g)
  let D (n : ℕ) : X →L[ℝ] X := (d n)⁻¹ • (P (d n)-ContinuousLinearMap.id ℝ X)
  have hd : Tendsto d atTop (𝓝[>] 0) := hε₀.comp (tendsto_add_atTop_nat _)
  have hn (n : ℕ) : ‖W n‖ ≤ C := by
    have h₁ : ‖G n-g‖ ≤ C*d n := h₀ (n+n₀) (Nat.le_add_left n₀ n)
    change ‖(d n)⁻¹ • (G n-g)‖ ≤ _
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (hε _).le)]
    exact (mul_le_mul_of_nonneg_left h₁ (inv_nonneg.mpr (hε _).le)).trans_eq (by
      rw [mul_left_comm,inv_mul_cancel₀ (ne_of_gt (hε _)),mul_one])
  have hW (n : ℕ) : (W n).val.1 = (D n).compLpL 2 τ g.val.1 := by
    let U := (P (d n)).compLpL 2 τ g.val.1
    have he : (G n).val.1 = U := rfl
    change (d n)⁻¹ • ((G n).val.1-g.val.1) = _
    rw [he]
    apply Lp.ext
    filter_upwards [Lp.coeFn_smul (d n)⁻¹ (U-g.val.1),Lp.coeFn_sub U g.val.1,
      (P (d n)).coeFn_compLpL g.val.1,(D n).coeFn_compLpL g.val.1] with t h₁ h₂ h₃ h₄
    change U t = _ at h₃
    rw [h₁,Pi.smul_apply,h₂,Pi.sub_apply,h₃,h₄]
    rfl
  let E := zeroTraceEvolutionOperator J A hA B hB
  have hEq : Tendsto (fun n => E (W n)) atTop (𝓝 F) := by
    refine (hF.comp hd).congr fun n => ?_
    change (d n)⁻¹ • (E (G n)-E g) = E ((d n)⁻¹ • (G n-g))
    rw [map_smul,map_sub]
  refine exists_zeroTraceEvolution_preimage_with_weak_tests J A hA B hB W hn F hEq f
    (fun i => (f' i).compLpL 2 τ g.val.1) ?_
  intro i
  have hq (x : X) : Tendsto (fun n => (f i).comp (D n) x) atTop (𝓝 (f' i x)) :=
    (hTest i x).comp hd
  refine (tendsto_compLpL_of_pointwise_scalar (fun n => (f i).comp (D n)) (f' i) g.val.1 hq).congr ?_
  intro n
  rw [hW]
  apply Lp.ext
  filter_upwards [((f i).comp (D n)).coeFn_compLpL g.val.1,
    (f i).coeFn_compLpL ((D n).compLpL 2 τ g.val.1),(D n).coeFn_compLpL g.val.1] with t ha hb hc
  rw [ha,hb,hc]
  rfl

end DufetelleMath.Analysis
