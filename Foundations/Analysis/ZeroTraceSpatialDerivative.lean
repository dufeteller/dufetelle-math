/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.ZeroTraceWeakDerivativeExtraction
import Foundations.Analysis.BochnerPointwiseOperatorLimit

/-! From bounded spatial graph differences to a zero-trace weak derivative. -/

open Filter InnerProductSpace MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology RealInnerProductSpace

set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace DufetelleMath.Analysis

variable {X ι : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  {μ : Measure ℝ} [IsFiniteMeasure μ] [NullSingletonClass μ] [SeparableSpace (Lp X 2 μ)]

/-- A first-order difference bound in the entire graph produces a weak
spatial derivative with both Bochner coordinates and zero initial trace. -/
theorem exists_zeroTraceTimeGraph_spatialDerivative_of_differenceBound
    (J : X →L[ℝ] X →L[ℝ] ℝ) (a : ℝ) (g : zeroTraceTimeGraph (μ := μ) J a)
    (P : ℝ → X →L[ℝ] X) (Q : ℝ → (X →L[ℝ] ℝ) →L[ℝ] (X →L[ℝ] ℝ))
    (hJ : ∀ d, J.comp (P d) = (Q d).comp J) {C : ℝ}
    (hG : ∀ᶠ d in 𝓝[>] (0 : ℝ), ‖zeroTraceTimeGraphMap (μ := μ) J J a (P d) (Q d) (hJ d) g-g‖ ≤ C*d)
    (f f' : ι → X →L[ℝ] ℝ)
    (hTest : ∀ i x, Tendsto (fun d : ℝ => f i (d⁻¹ • (P d x-x))) (𝓝[>] 0) (𝓝 (f' i x))) :
    ∃ G : zeroTraceTimeGraph (μ := μ) J a, ‖G‖ ≤ C ∧
      ∀ i, (f i).compLpL 2 μ G.val.1 = (f' i).compLpL 2 μ g.val.1 := by
  let ε (n : ℕ) : ℝ := 1/((n : ℝ)+1)
  have hε (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  have hε₀ : Tendsto ε atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2
    ⟨tendsto_one_div_add_atTop_nhds_zero_nat,Eventually.of_forall hε⟩
  obtain ⟨n₀,h₀⟩ := eventually_atTop.1 (hε₀.eventually hG)
  let d (n : ℕ) := ε (n+n₀)
  let G (n : ℕ) := zeroTraceTimeGraphMap (μ := μ) J J a (P (d n)) (Q (d n)) (hJ (d n)) g
  let W (n : ℕ) := (d n)⁻¹ • (G n-g)
  let D (n : ℕ) : X →L[ℝ] X := (d n)⁻¹ • (P (d n)-ContinuousLinearMap.id ℝ X)
  have hd : Tendsto d atTop (𝓝[>] 0) := hε₀.comp (tendsto_add_atTop_nat _)
  have hn (n : ℕ) : ‖W n‖ ≤ C := by
    have h₁ : ‖G n-g‖ ≤ C*d n := h₀ (n+n₀) (Nat.le_add_left n₀ n)
    change ‖(d n)⁻¹ • (G n-g)‖ ≤ _
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (hε _).le)]
    exact (mul_le_mul_of_nonneg_left h₁ (inv_nonneg.mpr (hε _).le)).trans_eq (by
      rw [mul_left_comm,inv_mul_cancel₀ (ne_of_gt (hε _)),mul_one])
  have hW (n : ℕ) : (W n).val.1 = (D n).compLpL 2 μ g.val.1 := by
    let U := (P (d n)).compLpL 2 μ g.val.1
    have he : (G n).val.1 = U := rfl
    change (d n)⁻¹ • ((G n).val.1-g.val.1) = _
    rw [he]
    apply Lp.ext
    filter_upwards [Lp.coeFn_smul (d n)⁻¹ (U-g.val.1),Lp.coeFn_sub U g.val.1,
      (P (d n)).coeFn_compLpL g.val.1,(D n).coeFn_compLpL g.val.1] with t h₁ h₂ h₃ h₄
    change U t = _ at h₃
    rw [h₁,Pi.smul_apply,h₂,Pi.sub_apply,h₃,h₄]
    rfl
  refine exists_zeroTraceTimeGraph_weakLimit_with_value_tests J a W hn f
    (fun i => (f' i).compLpL 2 μ g.val.1) ?_
  intro i
  have hq (x : X) : Tendsto (fun n => (f i).comp (D n) x) atTop (𝓝 (f' i x)) :=
    (hTest i x).comp hd
  refine (tendsto_compLpL_of_pointwise_scalar (fun n => (f i).comp (D n)) (f' i) g.val.1 hq).congr ?_
  intro n
  rw [hW]
  apply Lp.ext
  filter_upwards [((f i).comp (D n)).coeFn_compLpL g.val.1,
    (f i).coeFn_compLpL ((D n).compLpL 2 μ g.val.1),(D n).coeFn_compLpL g.val.1] with t ha hb hc
  rw [ha,hb,hc]
  rfl

end DufetelleMath.Analysis
