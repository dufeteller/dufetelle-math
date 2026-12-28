/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.TimeEnergyOperator

/-! Passing a parabolic estimate from one zero-trace graph to the next. -/

open MeasureTheory Set
open scoped BigOperators NNReal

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

/-- Uniform estimates on the lower graph and on the spatial commutators
give one bound on the higher graph for the entire operator family. -/
theorem exists_uniform_timeEnergyGraph_bound_of_lower_graph_estimate {ι P : Type*} [Fintype ι]
    (i₀ : ι) (J : H →L[ℝ] V) (J' : K →L[ℝ] F) (a : ℝ)
    (A : P → BoundedContinuousFunction ℝ (H →L[ℝ] V))
    (B : P → BoundedContinuousFunction ℝ (K →L[ℝ] F))
    (L : ι → H →L[ℝ] K) (Q : ι → V →L[ℝ] F)
    (hJ : ∀ i, J'.comp (L i) = (Q i).comp J)
    (h₀ : ∀ p, ∀ᵐ t ∂μ, ∀ u, Q i₀ (A p t u) = B p t (L i₀ u))
    (C : ι → ℝ) (hC : ∀ i, 0 ≤ C i)
    (hcomm : ∀ p i, ∀ᵐ t ∂μ, ∀ u, ‖B p t (L i u) - Q i (A p t u)‖ ≤ C i * ‖L i₀ u‖)
    {K₀ L₀ : ℝ} (hK₀ : 0 ≤ K₀) (hL₀ : ∀ p, ‖A p‖ ≤ L₀)
    (hlower : ∀ p (u : zeroTraceTimeGraph (μ := μ) J' a), ‖u‖ ≤ K₀ * ‖timeEnergyOperatorPath J' a (B p) u‖)
    (hvalue : ∀ u : zeroTraceTimeGraph (μ := μ) J a, ‖u.val.1‖ ≤ ∑ i, ‖(L i).compLpL 2 μ u.val.1‖) :
    ∃ B₀ : ℝ, 0 ≤ B₀ ∧ ∀ p (u : zeroTraceTimeGraph (μ := μ) J a),
      ‖u‖ ≤ B₀ * ‖timeEnergyOperatorPath J a (A p) u‖ := by
  let K₁ := ∑ i, K₀ * (‖(Q i).compLpL 2 μ‖ + C i * (K₀ * ‖(Q i₀).compLpL 2 μ‖))
  have hK₁ : 0 ≤ K₁ := Finset.sum_nonneg fun i _ =>
    mul_nonneg hK₀ (add_nonneg (norm_nonneg _) (mul_nonneg (hC i) (mul_nonneg hK₀ (norm_nonneg _))))
  refine ⟨max K₁ (1 + L₀ * K₁), hK₁.trans (le_max_left _ _), fun p u => ?_⟩
  have hu : ‖u‖ ≤ max K₁ (1 + ‖A p‖ * K₁) * ‖timeEnergyOperatorPath J a (A p) u‖ :=
    norm_timeEnergyGraph_le_of_lower_graph_estimate i₀ J J' a (A p) (B p) L Q hJ (h₀ p)
      C hC (hcomm p) hK₀ (hlower p) u (hvalue u)
  exact hu.trans (mul_le_mul_of_nonneg_right
    (max_le_max le_rfl (add_le_add le_rfl (mul_le_mul_of_nonneg_right (hL₀ p) hK₁))) (norm_nonneg _))

/-- A continuous family of invertible bounded operators on a compact
parameter space has a common lower norm bound. -/
theorem exists_uniform_bound_of_continuous_isInvertible {E F P : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace P] [CompactSpace P]
    (A : P → E →L[ℝ] F) (hA : Continuous A) (hi : ∀ p, (A p).IsInvertible) :
    ∃ C : ℝ≥0, ∀ p u, ‖u‖ ≤ (C : ℝ) * ‖A p u‖ := by
  classical
  let b (p : P) := ‖(A p).inverse‖ + 1
  have hb (p : P) : 0 < b p := by dsimp [b]; positivity
  have hinv (p : P) (u : E) : ‖u‖ ≤ b p * ‖A p u‖ := by
    have e : (A p).inverse (A p u) = u := (hi p).inverse_apply_self u
    calc
      ‖u‖ = ‖(A p).inverse (A p u)‖ := congrArg (fun x : E => ‖x‖) e.symm
      _ ≤ ‖(A p).inverse‖ * ‖A p u‖ := (A p).inverse.le_opNorm _
      _ ≤ b p * ‖A p u‖ := mul_le_mul_of_nonneg_right (by dsimp [b]; linarith) (norm_nonneg _)
  let U (p : P) := A ⁻¹' Metric.ball (A p) (1 / (2 * b p))
  have ho (p : P) : IsOpen (U p) := Metric.isOpen_ball.preimage hA
  have cover : (univ : Set P) ⊆ ⋃ p, U p := fun p _ =>
    mem_iUnion.mpr ⟨p, Metric.mem_ball_self (by positivity [hb p])⟩
  obtain ⟨Z,hZ⟩ := isCompact_univ.elim_finite_subcover U ho cover
  let C := ∑ p ∈ Z, 2 * b p
  have hc : 0 ≤ C := Finset.sum_nonneg fun p _ => by positivity [hb p]
  refine ⟨⟨C,hc⟩, fun q u => ?_⟩
  obtain ⟨p, hpZ, hq⟩ := mem_iUnion₂.mp (hZ (mem_univ q))
  have hn : ‖A p - A q‖ ≤ 1 / (2 * b p) := by
    have hm : dist (A q) (A p) < 1 / (2 * b p) := hq
    simpa only [dist_eq_norm, norm_sub_rev] using hm.le
  have ht : ‖A p u‖ ≤ ‖A q u‖ + ‖A p - A q‖ * ‖u‖ := calc
    ‖A p u‖ = ‖A q u + (A p - A q) u‖ := by rw [sub_apply, add_sub_cancel]
    _ ≤ ‖A q u‖ + ‖(A p - A q) u‖ := norm_add_le _ _
    _ ≤ _ := add_le_add le_rfl ((A p - A q).le_opNorm u)
  have half : b p * (‖A p - A q‖ * ‖u‖) ≤ 1 / 2 * ‖u‖ := by
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    have h := mul_le_mul_of_nonneg_left hn (hb p).le
    convert h using 1
    field_simp [(hb p).ne']
  have hu : ‖u‖ ≤ b p * ‖A q u‖ + 1 / 2 * ‖u‖ := calc
    _ ≤ b p * ‖A p u‖ := hinv p u
    _ ≤ b p * (‖A q u‖ + ‖A p - A q‖ * ‖u‖) := mul_le_mul_of_nonneg_left ht (hb p).le
    _ ≤ _ := by rw [mul_add]; exact add_le_add le_rfl half
  have hp0 (j : P) (_ : j ∈ Z) : 0 ≤ 2 * b j := by positivity [hb j]
  have bC : 2 * b p ≤ C := Finset.single_le_sum hp0 hpZ
  calc
    ‖u‖ ≤ (2 * b p) * ‖A q u‖ := by linarith
    _ ≤ C * ‖A q u‖ := mul_le_mul_of_nonneg_right bC (norm_nonneg _)

end DufetelleMath.Analysis
