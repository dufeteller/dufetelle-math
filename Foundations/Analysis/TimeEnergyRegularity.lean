import Foundations.Analysis.TimeEnergyOperator

/-! Passing a parabolic estimate from one zero-trace graph to the next. -/

open MeasureTheory
open scoped BigOperators

namespace DufetelleMath.Analysis

variable {H V K F : Type*}
  [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup K] [NormedSpace ℝ K] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [CompleteSpace V] [CompleteSpace F]
  {μ : Measure ℝ} [IsFiniteMeasure μ] [NullSingletonClass μ]

/-- An estimate on a lower zero-trace graph lifts to a higher one if a
finite family of maps controls the higher value field and the spatial
commutators are bounded by the value at a lower order. One of the maps
is the restriction, which intertwines the operators exactly. -/
theorem norm_timeEnergyGraph_le_of_lower_graph_estimate {ι : Type*} [Fintype ι]
    (i₀ : ι) (J : H →L[ℝ] V) (J' : K →L[ℝ] F) (a : ℝ)
    (A : BoundedContinuousFunction ℝ (H →L[ℝ] V))
    (B : BoundedContinuousFunction ℝ (K →L[ℝ] F))
    (P : ι → H →L[ℝ] K) (Q : ι → V →L[ℝ] F)
    (hJ : ∀ i, J'.comp (P i) = (Q i).comp J)
    (h₀ : ∀ᵐ t ∂μ, ∀ u, Q i₀ (A t u) = B t (P i₀ u))
    (C : ι → ℝ) (hC : ∀ i, 0 ≤ C i)
    (hcomm : ∀ i, ∀ᵐ t ∂μ, ∀ u, ‖B t (P i u) - Q i (A t u)‖ ≤ C i * ‖P i₀ u‖)
    {K₀ : ℝ} (hK₀ : 0 ≤ K₀)
    (hlower : ∀ u : zeroTraceTimeGraph (μ := μ) J' a, ‖u‖ ≤ K₀ * ‖timeEnergyOperatorPath J' a B u‖)
    (u : zeroTraceTimeGraph (μ := μ) J a)
    (hvalue : ‖u.val.1‖ ≤ ∑ i, ‖(P i).compLpL 2 μ u.val.1‖) :
    let K₁ := ∑ i, K₀ * (‖(Q i).compLpL 2 μ‖ + C i * (K₀ * ‖(Q i₀).compLpL 2 μ‖))
    ‖u‖ ≤ max K₁ (1 + ‖A‖ * K₁) * ‖timeEnergyOperatorPath J a A u‖ := by
  classical
  intro K₁
  let W := timeEnergyOperatorPath (μ := μ) J a A u
  let L := timeEnergyOperatorPath (μ := μ) J' a B
  let R (i : ι) := zeroTraceTimeGraphMap (μ := μ) J J' a (P i) (Q i) (hJ i) u
  let S (i : ι) := (Q i).compLpL 2 μ
  have hre (i : ι) : ‖(P i).compLpL 2 μ u.val.1‖ ≤ ‖R i‖ := le_max_left _ _
  have e₀ : S i₀ W = L (R i₀) :=
    DFunLike.congr_fun (timeEnergyOperatorPath_comp_graphMap J J' a A B (P i₀) (Q i₀) (hJ i₀) h₀) u
  have hR₀ : ‖(P i₀).compLpL 2 μ u.val.1‖ ≤ (K₀ * ‖S i₀‖) * ‖W‖ := calc
    _ ≤ ‖R i₀‖ := hre i₀
    _ ≤ K₀ * ‖L (R i₀)‖ := hlower _
    _ = K₀ * ‖S i₀ W‖ := congrArg (fun w : Lp F 2 μ => K₀ * ‖w‖) e₀.symm
    _ ≤ K₀ * (‖S i₀‖ * ‖W‖) := mul_le_mul_of_nonneg_left ((S i₀).le_opNorm _) hK₀
    _ = (K₀ * ‖S i₀‖) * ‖W‖ := (mul_assoc _ _ _).symm
  have hi (i : ι) :
      ‖(P i).compLpL 2 μ u.val.1‖ ≤ (K₀ * (‖S i‖ + C i * (K₀ * ‖S i₀‖))) * ‖W‖ := by
    have hc : ‖L (R i) - S i W‖ ≤ C i * ‖(P i₀).compLpL 2 μ u.val.1‖ :=
      norm_timeEnergyOperatorPath_commutator_le J J' a A B (P i) (Q i) (hJ i)
        (P i₀) (hC i) (hcomm i) u
    have tri : ‖L (R i)‖ ≤ ‖L (R i) - S i W‖ + ‖S i W‖ := calc
      ‖L (R i)‖ = ‖L (R i) - S i W + S i W‖ := by rw [sub_add_cancel]
      _ ≤ _ := norm_add_le _ _
    calc
      _ ≤ ‖R i‖ := hre i
      _ ≤ K₀ * ‖L (R i)‖ := hlower _
      _ ≤ K₀ * (‖L (R i) - S i W‖ + ‖S i W‖) :=
        mul_le_mul_of_nonneg_left tri hK₀
      _ ≤ K₀ * (C i * ((K₀ * ‖S i₀‖) * ‖W‖) + ‖S i‖ * ‖W‖) :=
        mul_le_mul_of_nonneg_left
          (add_le_add (hc.trans (mul_le_mul_of_nonneg_left hR₀ (hC i))) ((S i).le_opNorm _)) hK₀
      _ = _ := by ring
  have hb : ‖u.val.1‖ ≤ K₁ * ‖W‖ := by
    refine hvalue.trans ((Finset.sum_le_sum fun i _ => hi i).trans_eq ?_)
    exact (Finset.sum_mul ..).symm
  exact norm_timeEnergyGraph_le_of_value_bound J a A u hb

end DufetelleMath.Analysis
