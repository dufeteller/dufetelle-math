/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Nonsingular
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

/-! Rank of the weighted time blocks in the finite smile market. -/

open Real MeasureTheory Set Filter
open scoped BigOperators Matrix Topology

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

/-- Disjointly supported tests have a strictly positive diagonal
weighted Gram matrix under a law of full topological support. -/
theorem smile_gram_eq_positive_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : Measure ℝ) [IsFiniteMeasureOnCompacts μ] [Measure.IsOpenPosMeasure μ]
    (h : ι → ℝ → ℝ) (hc : ∀ i, Continuous (h i)) (hs : ∀ i, HasCompactSupport (h i))
    (hne : ∀ i, h i ≠ 0)
    (hd : Pairwise fun i j => Disjoint (Function.support (h i)) (Function.support (h j))) :
    ∃ d : ι → ℝ, (∀ i, 0 < d i) ∧
      (fun i j => ∫ x, h i x*h j x ∂μ) = Matrix.diagonal d := by
  let d := fun i => ∫ x, (h i x)^2 ∂μ
  have hdPos (i : ι) : 0 < d i := by
    have hSq : (fun x => (h i x)^2) ≠ 0 := by
      intro he
      apply hne i
      funext x
      have hx : (h i x)^2 = 0 := congrFun he x
      exact (sq_eq_zero_iff.mp hx)
    obtain ⟨x,hx⟩ := Function.ne_iff.mp hSq
    exact ((hc i).pow 2).integral_pos_of_hasCompactSupport_nonneg_nonzero
      (by simpa only [pow_two,Pi.mul_apply] using (hs i).mul_right (f' := h i)) (fun _ => sq_nonneg _) hx
  refine ⟨d,hdPos,?_⟩
  ext i j
  by_cases hEq : i=j
  · subst j
    simp only [Matrix.diagonal_apply_eq,d,pow_two]
  · rw [Matrix.diagonal_apply_ne _ hEq]
    apply integral_eq_zero_of_ae
    apply ae_of_all
    intro x
    by_cases hi : x ∈ Function.support (h i)
    · have hj : x ∉ Function.support (h j) := fun hz => Set.disjoint_left.mp (hd hEq) hi hz
      have h₀ : h j x = 0 := not_not.mp hj
      simp only [h₀,mul_zero,Pi.zero_apply]
    · have h₀ : h i x = 0 := not_not.mp hi
      simp only [h₀,zero_mul,Pi.zero_apply]

/-- A strictly row-diagonally dominant real matrix has nonzero
determinant, by testing a maximal coordinate of a kernel vector. -/
theorem det_ne_zero_of_strict_row_dominance {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ)
    (hA : ∀ i, (∑ j ∈ Finset.univ.erase i, |A i j|) < |A i i|) :
    A.det ≠ 0 := by
  have hKer (x : ι → ℝ) (hx : A *ᵥ x = 0) : x = 0 := by
    by_contra hne
    obtain ⟨j,hj⟩ := Function.ne_iff.mp hne
    obtain ⟨i,hi,hiMax⟩ := Finset.exists_max_image Finset.univ (fun k => |x k|) ⟨j,Finset.mem_univ _⟩
    have hj₀ : 0 < |x j| := abs_pos.mpr hj
    have hi₀ : 0 < |x i| := hj₀.trans_le (hiMax j (Finset.mem_univ _))
    have hEq : ∑ k, A i k*x k = 0 := congrFun hx i
    have hRow : (∑ k ∈ Finset.univ.erase i, A i k*x k)+A i i*x i = 0 := by
      rw [Finset.sum_erase_add _ _ hi]
      exact hEq
    have he : |A i i| * |x i| = |∑ k ∈ Finset.univ.erase i, A i k*x k| := by
      rw [← abs_mul,show A i i*x i = -(∑ k ∈ Finset.univ.erase i, A i k*x k) by linarith only [hRow],abs_neg]
    have hb : |∑ k ∈ Finset.univ.erase i, A i k*x k| ≤
        (∑ k ∈ Finset.univ.erase i, |A i k|) * |x i| := by
      rw [Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hiMax k (Finset.mem_univ _)) (abs_nonneg _)
    exact (not_lt_of_ge (he.le.trans hb)) (mul_lt_mul_of_pos_right (hA i) hi₀)
  have hInj : Function.Injective (fun x => A *ᵥ x) := by
    intro x y he
    change A *ᵥ x = A *ᵥ y at he
    apply eq_of_sub_eq_zero
    exact hKer (x-y) (by rw [Matrix.mulVec_sub,he,sub_self])
  exact (isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det A).mp (Matrix.mulVec_injective_iff_isUnit.mp hInj)))

/-- Pointwise convergence of finite quote blocks to a strictly
positive diagonal implies invertibility on all sufficiently narrow
positive cells. The matrices here are the quotients by cell width. -/
theorem eventually_det_ne_zero_of_tendsto_positive_diagonal
    {ι : Type*} [Fintype ι] [DecidableEq ι] {l : Filter ℝ}
    (A : ℝ → Matrix ι ι ℝ) (d : ι → ℝ) (hd : ∀ i, 0 < d i)
    (hLimit : ∀ i j, Tendsto (fun δ => A δ i j) l (𝓝 (Matrix.diagonal d i j))) :
    ∀ᶠ δ in l, (A δ).det ≠ 0 := by
  have hDom (i : ι) : ∀ᶠ δ in l,
      (∑ j ∈ Finset.univ.erase i, |A δ i j|) < |A δ i i| := by
    have hOff : Tendsto (fun δ => ∑ j ∈ Finset.univ.erase i, |A δ i j|) l (𝓝 0) := by
      have h := tendsto_finsetSum (Finset.univ.erase i) (fun j hj => (hLimit i j).abs)
      have he : (∑ j ∈ Finset.univ.erase i, |Matrix.diagonal d i j|) = 0 :=
        Finset.sum_eq_zero fun j hj => by
          rw [Matrix.diagonal_apply_ne d (Finset.ne_of_mem_erase hj).symm,abs_zero]
      rwa [he] at h
    have hDiag := (hLimit i i).abs
    rw [Matrix.diagonal_apply_eq,abs_of_pos (hd i)] at hDiag
    exact hOff.eventually_lt hDiag (hd i)
  filter_upwards [eventually_all.mpr hDom] with δ hδ
  exact det_ne_zero_of_strict_row_dominance (A δ) hδ

/-- Later maturity perturbations vanish in earlier quotes. The
resulting block triangular Jacobian is invertible once every
same-maturity block has strict row dominance. -/
theorem det_ne_zero_of_causal_smile_blocks {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [LinearOrder κ]
    (A : Matrix ι ι ℝ) (maturity : ι → κ)
    (hCausal : ∀ i j, maturity i < maturity j → A i j = 0)
    (hDom : ∀ k : κᵒᵈ, ∀ i,
      (∑ j ∈ Finset.univ.erase i, |A.toSquareBlock (fun i => OrderDual.toDual (maturity i)) k i j|) <
        |A.toSquareBlock (fun i => OrderDual.toDual (maturity i)) k i i|) :
    A.det ≠ 0 := by
  let b := fun i => OrderDual.toDual (maturity i)
  have hTriangular : A.BlockTriangular b := fun i j h => hCausal i j h
  rw [hTriangular.det_fintype]
  exact Finset.prod_ne_zero_iff.mpr fun k _ =>
    det_ne_zero_of_strict_row_dominance (A.toSquareBlock b k) (hDom k)

end DufetelleMath.MathematicalFinance
