/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.WeakScalarPriceJetLeibniz
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! Multiplication of finite vector-valued price jets by scalar price jets. -/

open Filter MeasureTheory Set

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace DufetelleMath.Analysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The order-`k` jet of a scalar multiplier times a vector state. -/
noncomputable def vectorPriceJetProduct (u : ℕ → ℝ → ℝ) (v : ℕ → ℝ → E) (k : ℕ) (x : ℝ) : E :=
  ∑ i ∈ Finset.range (k+1), (k.choose i : ℝ) • (u i x • v (k-i) x)

/-- The mixed weak Leibniz rule holds on a band when the lower scalar
and vector jets have absolutely continuous representatives. -/
theorem vectorPriceJetProduct_AC_derivative (u : ℕ → ℝ → ℝ) (v : ℕ → ℝ → E)
    {a b : ℝ} {n k : ℕ} (hk : k < n)
    (hu : ∀ i < n, AbsolutelyContinuousOnInterval (u i) a b)
    (hv : ∀ i < n, AbsolutelyContinuousOnInterval (v i) a b)
    (hDu : ∀ i < n, ∀ᵐ x ∂volume.restrict (Ioc a b), HasDerivAt (u i) (u (i+1) x) x)
    (hDv : ∀ i < n, ∀ᵐ x ∂volume.restrict (Ioc a b), HasDerivAt (v i) (v (i+1) x) x) :
    AbsolutelyContinuousOnInterval (vectorPriceJetProduct u v k) a b ∧
      (∀ᵐ x ∂volume.restrict (Ioc a b), HasDerivAt (vectorPriceJetProduct u v k) (vectorPriceJetProduct u v (k+1) x) x) := by
  let μ := volume.restrict (Ioc a b)
  let term (i : ℕ) : ℝ → E := (k.choose i : ℝ) • (u i • v (k-i))
  have hterm (i : ℕ) (hi : i ∈ Finset.range (k+1)) : AbsolutelyContinuousOnInterval (term i) a b := by
    have hi' : i ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    exact ((hu i (hi'.trans_lt hk)).smul (hv (k-i) ((Nat.sub_le _ _).trans_lt hk))).const_smul _
  have hACzero : AbsolutelyContinuousOnInterval (fun _ : ℝ => (0 : E)) a b :=
    (contDiffOn_const : ContDiffOn ℝ 1 (fun _ : ℝ => (0 : E)) (uIcc a b)).absolutelyContinuousOnInterval
  have hACsum (s : Finset ℕ) (hs : s ⊆ Finset.range (k+1)) :
      AbsolutelyContinuousOnInterval (fun x => ∑ i ∈ s, term i x) a b := by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using hACzero
    | @insert i s hi ih =>
      have hi' : i ∈ Finset.range (k+1) := hs (Finset.mem_insert_self _ _)
      have hs' : s ⊆ Finset.range (k+1) := (Finset.subset_insert _ _).trans hs
      refine ((hterm i hi').add (ih hs')).congr fun x _ => ?_
      rw [Finset.sum_insert hi]
      rfl
  refine ⟨hACsum _ (by rfl),?_⟩
  have huAE : ∀ᵐ x ∂μ, ∀ i ∈ Finset.range (k+1), HasDerivAt (u i) (u (i+1) x) x :=
    (eventually_all_finset _).mpr fun i hi => hDu i ((Nat.le_of_lt_succ (Finset.mem_range.mp hi)).trans_lt hk)
  have hvAE : ∀ᵐ x ∂μ, ∀ i ∈ Finset.range (k+1), HasDerivAt (v (k-i)) (v (k-i+1) x) x :=
    (eventually_all_finset _).mpr fun i _ => hDv (k-i) ((Nat.sub_le _ _).trans_lt hk)
  filter_upwards [huAE,hvAE] with x hu' hv'
  have hSum := HasDerivAt.sum (u := Finset.range (k+1)) fun i hi =>
    ((hu' i hi).smul (hv' i hi)).const_smul (k.choose i : ℝ)
  have hFun : vectorPriceJetProduct u v k = ∑ i ∈ Finset.range (k+1), term i := by
    funext y
    simp only [vectorPriceJetProduct,Finset.sum_apply,term,Pi.smul_apply,Pi.smul_apply']
  have he : (∑ i ∈ Finset.range (k+1), (k.choose i : ℝ) • (u (i+1) x • v (k-i) x+u i x • v (k-i+1) x)) =
      vectorPriceJetProduct u v (k+1) x := by
    calc
      _ = (∑ i ∈ Finset.range (k+1), (k.choose i : ℝ) • (u i x • v (k+1-i) x))+
          ∑ i ∈ Finset.range (k+1), (k.choose i : ℝ) • (u (i+1) x • v (k-i) x) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i hi
        have hi' := Finset.mem_range.mp hi
        rw [show k+1-i = k-i+1 by omega,smul_add,add_comm]
      _ = _ := by
        simpa only [Nat.cast_smul_eq_nsmul,vectorPriceJetProduct] using
          (Finset.sum_choose_succ_nsmul (fun i l => u i x • v l x) k).symm
  rw [hFun,← he]
  simpa only [term,add_comm] using hSum

end DufetelleMath.Analysis
