/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.Matrix.Mul
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible

/-! A posteriori bounds and exact minimization for conforming linear sensitivities. -/

open scoped InnerProductSpace BigOperators Topology Matrix
open Filter

namespace DufetelleMath.Analysis

section ResidualBounds

variable {X Y V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The true tangent error is controlled by the continuous residual and the
operator norm of the inverse. This bound applies to every candidate. -/
theorem norm_inverse_sub_le_residual (L : X →L[ℝ] Y) (hL : L.IsInvertible) {B : ℝ}
    (hB : ‖L.inverse‖ ≤ B) (f : Y) (w : X) :
    ‖L.inverse f - w‖ ≤ B * ‖f - L w‖ := by
  calc
    _ = ‖L.inverse (f - L w)‖ := by rw [map_sub, hL.inverse_apply_self]
    _ ≤ _ := L.inverse.le_of_opNorm_le hB _

/-- A computed source and operator give a certified estimate when their
errors in the continuous source and operator norms are bounded. -/
theorem norm_inverse_sub_le_approximate_residual (L K : X →L[ℝ] Y) (hL : L.IsInvertible)
    {B εL εf : ℝ} (hB : ‖L.inverse‖ ≤ B) (hK : ‖L - K‖ ≤ εL)
    (f g : Y) (hg : ‖f - g‖ ≤ εf) (w : X) :
    ‖L.inverse f - w‖ ≤ B * (‖g - K w‖ + εf + εL * ‖w‖) := by
  have he : f - L w = ((g - K w) + (f - g)) - (L - K) w := by
    simp only [sub_apply]
    abel
  apply (norm_inverse_sub_le_residual L hL hB f w).trans
  apply mul_le_mul_of_nonneg_left _ ((norm_nonneg _).trans hB)
  rw [he]
  exact (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add_right hg _))
    ((L - K).le_of_opNorm_le hK w))

/-- A bounded observable of the tangent inherits the residual certificate. -/
theorem norm_observation_sub_le_residual (L : X →L[ℝ] Y) (hL : L.IsInvertible)
    {B : ℝ} (hB : ‖L.inverse‖ ≤ B) (observe : X →L[ℝ] V) (f : Y) (w : X) :
    ‖observe (L.inverse f) - observe w‖ ≤ ‖observe‖ * B * ‖f - L w‖ := by
  rw [← map_sub, mul_assoc]
  exact (observe.le_opNorm _).trans (mul_le_mul_of_nonneg_left
    (norm_inverse_sub_le_residual L hL hB f w) (norm_nonneg _))

private theorem scaled_residual_le_scaled_approximation
    (L : X →L[ℝ] Y) (hL : L.IsInvertible) {B : ℝ} (hB : 0 ≤ B)
    (f : Y) (w v : X) (h : ‖L w - f‖ ≤ ‖L v - f‖) :
    B * ‖f - L w‖ ≤ B * ‖L‖ * ‖L.inverse f - v‖ := by
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hB
  have he : f - L v = L (L.inverse f - v) := by rw [map_sub, hL.self_apply_inverse]
  rw [norm_sub_rev f (L w)]
  exact h.trans (by rw [norm_sub_rev (L v) f, he]; exact L.le_opNorm _)

end ResidualBounds

section Convergence

variable {X Y ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Conforming least-squares solutions converge as soon as there are conforming
approximants in the state norm. The limiting filter may vary both discretizations. -/
theorem tendsto_conforming_leastSquares
    (L : X →L[ℝ] Y) (hL : L.IsInvertible) {B : ℝ} (hB : ‖L.inverse‖ ≤ B)
    (f : Y) (W : ι → Submodule ℝ X) (w v : ι → X) (l : Filter ι)
    (hv : ∀ i, v i ∈ W i) (hm : ∀ i, ∀ a ∈ W i, ‖L (w i) - f‖ ≤ ‖L a - f‖)
    (hlim : Tendsto v l (𝓝 (L.inverse f))) : Tendsto w l (𝓝 (L.inverse f)) := by
  have hbound (i : ι) : ‖w i - L.inverse f‖ ≤ B * ‖L‖ * ‖v i - L.inverse f‖ := by
    rw [norm_sub_rev (w i), norm_sub_rev (v i)]
    exact (norm_inverse_sub_le_residual L hL hB f (w i)).trans
      (scaled_residual_le_scaled_approximation L hL ((norm_nonneg _).trans hB)
        f (w i) (v i) (hm i (v i) (hv i)))
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun i => norm_nonneg _) hbound ?_)
  simpa only [mul_zero] using
    (tendsto_iff_norm_sub_tendsto_zero.mp hlim).const_mul (B * ‖L‖)

end Convergence

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- Finite-dimensional conforming least squares has a unique minimizer.
Projection in source space gives the best residual, and the inverse bound
gives the resulting tangent quasi-optimality. -/
theorem existsUnique_conforming_leastSquares
    (L : X →L[ℝ] Y) (hL : L.IsInvertible) (W : Submodule ℝ X) [FiniteDimensional ℝ W]
    {B : ℝ} (hB : ‖L.inverse‖ ≤ B) (f : Y) :
    ∃! w : X, w ∈ W ∧
      (∀ v ∈ W, ‖L w - f‖ ≤ ‖L v - f‖) ∧
      ‖L.inverse f - w‖ ≤ B * ‖f - L w‖ ∧
      ∀ v ∈ W, B * ‖f - L w‖ ≤ B * ‖L‖ * ‖L.inverse f - v‖ := by
  let U := W.map L.toLinearMap
  let _ : FiniteDimensional ℝ U := inferInstanceAs (FiniteDimensional ℝ (W.map L.toLinearMap))
  let _ : CompleteSpace U := FiniteDimensional.complete ℝ U
  let y := U.starProjection f
  have hy : y ∈ U := by
    change U.starProjection f ∈ U
    rw [U.starProjection_apply]
    exact (U.orthogonalProjectionOnto f).prop
  obtain ⟨w, hw, he⟩ := Submodule.mem_map.mp hy
  have hm (v : X) (hv : v ∈ W) : ‖L w - f‖ ≤ ‖L v - f‖ := by
    rw [norm_sub_rev (L w), norm_sub_rev (L v), show L w = y from he,
      Submodule.starProjection_minimal]
    have hv' : L v ∈ U := Submodule.mem_map.mpr ⟨v, hv, rfl⟩
    exact ciInf_le ⟨0, Set.forall_mem_range.mpr fun _ => norm_nonneg _⟩ (⟨L v, hv'⟩ : U)
  refine ⟨w, ⟨hw, hm, norm_inverse_sub_le_residual L hL hB f w, ?_⟩, ?_⟩
  · intro v hv
    exact scaled_residual_le_scaled_approximation L hL ((norm_nonneg _).trans hB) f w v (hm v hv)
  · intro v hv
    have hv' : L v ∈ U := Submodule.mem_map.mpr ⟨v, hv.1, rfl⟩
    have hEq : ‖f - L v‖ = ‖f - y‖ := by
      rw [← show L w = y from he, norm_sub_rev f (L w), norm_sub_rev f (L v)]
      exact le_antisymm (hv.2.1 w hw) (hm v hv.1)
    have hNorm : ‖f - L v‖ = ⨅ x : U, ‖f - x‖ :=
      hEq.trans (Submodule.starProjection_minimal f)
    have he' := U.eq_starProjection_of_mem_of_inner_eq_zero hv'
      ((U.norm_eq_iInf_iff_inner_eq_zero hv').mp hNorm)
    exact hL.injective (he'.symm.trans he.symm)

/-- The normal equations express orthogonality of the residual to all
images of conforming trial functions. -/
theorem conforming_leastSquares_inner_residual_eq_zero
    (L : X →L[ℝ] Y) (W : Submodule ℝ X) [FiniteDimensional ℝ W]
    (f : Y) {w : X} (hw : w ∈ W) (hm : ∀ v ∈ W, ‖L w - f‖ ≤ ‖L v - f‖)
    (a : X) (ha : a ∈ W) : ⟪L a, f - L w⟫_ℝ = 0 := by
  let U := W.map L.toLinearMap
  let _ : FiniteDimensional ℝ U := inferInstanceAs (FiniteDimensional ℝ (W.map L.toLinearMap))
  let _ : CompleteSpace U := FiniteDimensional.complete ℝ U
  have hw' : L w ∈ U := Submodule.mem_map.mpr ⟨w, hw, rfl⟩
  have ha' : L a ∈ U := Submodule.mem_map.mpr ⟨a, ha, rfl⟩
  have hEq : ‖f - L w‖ = ⨅ x : U, ‖f - x‖ := by
    apply le_antisymm
    · apply le_ciInf
      rintro ⟨x, hx⟩
      obtain ⟨v, hv, rfl⟩ := Submodule.mem_map.mp hx
      change ‖f - L w‖ ≤ ‖f - L v‖
      rw [norm_sub_rev f (L w), norm_sub_rev f (L v)]
      exact hm v hv
    · exact ciInf_le ⟨0, Set.forall_mem_range.mpr fun _ => norm_nonneg _⟩ (⟨L w, hw'⟩ : U)
  rw [real_inner_comm]
  exact ((U.norm_eq_iInf_iff_inner_eq_zero hw').mp hEq) (L a) ha'

/-- Coordinates of a conforming minimizer solve the Gram system with the
source inner products as the right-hand side. -/
theorem conforming_leastSquares_normal_equations {ι : Type*} [Fintype ι]
    (L : X →L[ℝ] Y) (W : Submodule ℝ X) [FiniteDimensional ℝ W]
    (basis : ι → X) (hbasis : ∀ i, basis i ∈ W) (f : Y) (c : ι → ℝ)
    (hm : ∀ v ∈ W, ‖L (∑ i, c i • basis i) - f‖ ≤ ‖L v - f‖) :
    (fun i j => ⟪L (basis i), L (basis j)⟫_ℝ : Matrix ι ι ℝ) *ᵥ c =
      fun i => ⟪L (basis i), f⟫_ℝ := by
  have hw : (∑ i, c i • basis i) ∈ W := W.sum_mem fun i _ => W.smul_mem (c i) (hbasis i)
  funext i
  have hi := conforming_leastSquares_inner_residual_eq_zero L W f hw hm (basis i) (hbasis i)
  rw [inner_sub_right, sub_eq_zero] at hi
  simpa only [Matrix.mulVec, dotProduct, map_sum, map_smul, inner_sum,
    real_inner_smul_right, mul_comm] using hi.symm

/-- The Gram matrix assembled from the true source inner products has the
quadratic form of the squared image norm. -/
theorem conforming_leastSquares_gram_quadratic_form {ι : Type*} [Fintype ι]
    (L : X →L[ℝ] Y) (basis : ι → X) (c : ι → ℝ) :
    (∑ i, ∑ j, c i * c j * ⟪L (basis i), L (basis j)⟫_ℝ) = ‖L (∑ i, c i • basis i)‖^2 := by
  rw [← real_inner_self_eq_norm_sq, map_sum]
  simp only [map_smul, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [real_inner_comm (L (basis j)) (L (basis i)), mul_assoc]

/-- The normal-equation matrix is positive definite on a linearly independent
conforming basis if the parabolic operator is injective. -/
theorem conforming_leastSquares_gram_pos {ι : Type*} [Fintype ι]
    (L : X →L[ℝ] Y) (hL : Function.Injective L) (basis : ι → X) (hbasis : LinearIndependent ℝ basis)
    (c : ι → ℝ) (hc : c ≠ 0) :
    0 < ∑ i, ∑ j, c i * c j * ⟪L (basis i), L (basis j)⟫_ℝ := by
  rw [conforming_leastSquares_gram_quadratic_form]
  have hn : L (∑ i, c i • basis i) ≠ 0 := by
    intro hz
    have hsum : (∑ i, c i • basis i) = 0 := hL (hz.trans (map_zero L).symm)
    exact hc (funext (Fintype.linearIndependent_iff.mp hbasis c hsum))
  exact pow_pos (norm_pos_iff.mpr hn) _

/-- One transposed matrix solve evaluates any right-hand side after the
conforming normal equations have been solved for that direction. -/
theorem conforming_leastSquares_transpose_value {ι : Type*} [Fintype ι]
    (A : Matrix ι ι ℝ) (c d z payoff : ι → ℝ)
    (hc : A *ᵥ c = d) (hz : Aᵀ *ᵥ z = payoff) : payoff ⬝ᵥ c = z ⬝ᵥ d := by
  rw [← hz, dotProduct_comm, Matrix.dotProduct_transpose_mulVec, hc]

end DufetelleMath.Analysis
