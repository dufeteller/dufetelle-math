/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.SmileQuoteBlocks
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Prescribed-strike spot profiles and a quantitative narrow-cell
rank condition for the put Jacobian. -/

open Real Set MeasureTheory
open scoped BigOperators Topology ContDiff

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

/-- At any finite list of distinct log strikes there are smooth,
compact profiles taking the Kronecker values that diagonalize the
put gamma contribution. -/
theorem exists_compact_fixedStrike_profiles {ι : Type*} [Fintype ι] [DecidableEq ι]
    (k : ι → ℝ) (hk : Function.Injective k) :
    ∃ h : ι → ℝ → ℝ, (∀ i, HasCompactSupport (h i) ∧ ContDiff ℝ ∞ (h i) ∧
      range (h i) ⊆ Icc 0 1) ∧ ∀ i j, h i (k j) = if i = j then 1 else 0 := by
  let other := fun i => k '' ((Finset.univ.erase i : Finset ι) : Set ι)
  have hFin (i) : (other i).Finite := ((Finset.univ.erase i).finite_toSet).image _
  have hNbhd (i) : (other i)ᶜ ∈ 𝓝 (k i) := by
    apply (hFin i).isClosed.isOpen_compl.mem_nhds
    intro h
    obtain ⟨j,hj,e⟩ := h
    exact (Finset.ne_of_mem_erase hj) (hk e)
  have hExist (i) := exists_contDiff_tsupport_subset (n := ⊤) (hNbhd i)
  choose h hh using hExist
  refine ⟨h,fun i => ⟨(hh i).2.1,(hh i).2.2.1,(hh i).2.2.2.1⟩,?_⟩
  intro i j
  by_cases hij : i=j
  · subst j
    simpa using (hh i).2.2.2.2
  · rw [ite_eq_right (fun h => False.elim (hij h))]
    apply not_not.mp
    intro hn
    have hOutside := (hh i).1 (subset_closure (show k j ∈ Function.support (h i) from hn))
    exact hOutside ⟨j,Finset.mem_erase_of_ne_of_mem (Ne.symm hij) (Finset.mem_univ _),rfl⟩

/-- The lower bound for the weighted density transfers to the main
term of the fixed-strike put block by integration against a
nonnegative time cutoff. -/
theorem fixedStrike_smile_main_diagonal_lower {a b β K δ χ d : ℝ}
    {e p : ℝ → ℝ} (hab : a ≤ b) (hβ : 0 ≤ β) (hK : 0 ≤ K)
    (he : IntervalIntegrable e volume a b) (hep : IntervalIntegrable (fun t => e t*p t) volume a b)
    (he₀ : ∀ᵐ t ∂volume.restrict (Ioc a b), 0 ≤ e t)
    (hp : ∀ᵐ t ∂volume.restrict (Ioc a b), d ≤ p t)
    (hCutoff : ∫ t in a..b, e t = δ*χ) :
    β*K*δ*χ*d ≤ β*K*(∫ t in a..b, e t*p t) := by
  rw [intervalIntegral.integral_of_le hab] at hCutoff ⊢
  have hEI := ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).1 he).mul_const d
  have hEPI := (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).1 hep
  have h := integral_mono_ae hEI hEPI (by
    filter_upwards [he₀,hp] with t ht hp'
    exact mul_le_mul_of_nonneg_left hp' ht)
  rw [integral_mul_const,hCutoff] at h
  rw [show β*K*δ*χ*d = β*K*(δ*χ*d) by ring]
  exact mul_le_mul_of_nonneg_left h (mul_nonneg hβ hK)

/-- A diagonal main term of size at least m*δ stays invertible
under the uniform entrywise C*δ^(3/2) rank remainder for prescribed
strike puts, with explicit sufficient cell width. -/
theorem det_ne_zero_of_fixedStrike_smile_remainder {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℝ) (R : Matrix ι ι ℝ) {m C δ : ℝ} (hδ : 0 < δ)
    (hd : ∀ i, m*δ ≤ d i) (hR : ∀ i j, |R i j| ≤ C*δ*Real.sqrt δ)
    (hWidth : Fintype.card ι*C*Real.sqrt δ < m) :
    (Matrix.diagonal d+R).det ≠ 0 := by
  apply det_ne_zero_of_strict_row_dominance
  intro i
  have hMain : (Fintype.card ι:ℝ)*(C*δ*Real.sqrt δ) < d i := by
    have he := mul_lt_mul_of_pos_right hWidth hδ
    exact (by nlinarith only [he] : (Fintype.card ι:ℝ)*(C*δ*Real.sqrt δ) < m*δ).trans_le (hd i)
  have hSum : (∑ j, |R i j|) < d i :=
    (calc
      _ ≤ ∑ _ : ι, C*δ*Real.sqrt δ := Finset.sum_le_sum fun j _ => hR i j
      _ = (Fintype.card ι:ℝ)*(C*δ*Real.sqrt δ) := by simp).trans_lt hMain
  have hSplit := Finset.sum_erase_add Finset.univ (fun j => |R i j|) (Finset.mem_univ i)
  have hOff : (∑ j ∈ Finset.univ.erase i, |(Matrix.diagonal d+R) i j|) =
      ∑ j ∈ Finset.univ.erase i, |R i j| := by
    apply Finset.sum_congr rfl
    intro j hj
    simp only [Matrix.add_apply, Matrix.diagonal_apply_ne _ (Finset.ne_of_mem_erase hj).symm,zero_add]
  rw [hOff,Matrix.add_apply,Matrix.diagonal_apply_eq]
  have hDiag : d i ≤ |d i+R i i|+|R i i| := by
    have h := le_abs_self (d i+R i i)
    have hr := neg_le_abs (R i i)
    linarith only [h,hr]
  linarith only [hDiag,hSum,hSplit]

end DufetelleMath.MathematicalFinance
