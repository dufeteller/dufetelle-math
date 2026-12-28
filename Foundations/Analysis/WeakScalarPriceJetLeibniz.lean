/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.UnitIntervalScalarSobolevProduct
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Order.Filter.Finite

/-! Leibniz rule for finite absolutely continuous scalar price jets. -/

open Filter MeasureTheory Set

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace DufetelleMath.Analysis

/-- The order-`k` product of two finite scalar weak jets. -/
noncomputable def scalarPriceJetProduct (u v : ℕ → ℝ → ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (k+1), (k.choose i : ℝ)*(u i x*v (k-i) x)

/-- On a band each product jet below the top order is absolutely
continuous, with weak derivative equal to the next Leibniz jet. -/
theorem scalarPriceJetProduct_AC_derivative (u v : ℕ → ℝ → ℝ) {a b : ℝ} (hab : a ≤ b) {n k : ℕ} (hk : k < n)
    (hu : ∀ i < n, AbsolutelyContinuousOnInterval (u i) a b)
    (hv : ∀ i < n, AbsolutelyContinuousOnInterval (v i) a b)
    (hDu : ∀ i < n, deriv (u i) =ᵐ[volume.restrict (Ioc a b)] u (i+1))
    (hDv : ∀ i < n, deriv (v i) =ᵐ[volume.restrict (Ioc a b)] v (i+1)) :
    AbsolutelyContinuousOnInterval (scalarPriceJetProduct u v k) a b ∧
      deriv (scalarPriceJetProduct u v k) =ᵐ[volume.restrict (Ioc a b)] scalarPriceJetProduct u v (k+1) := by
  let μ := volume.restrict (Ioc a b)
  let term (i : ℕ) (x : ℝ) := (k.choose i : ℝ)*(u i x*v (k-i) x)
  have hterm (i : ℕ) (hi : i ∈ Finset.range (k+1)) : AbsolutelyContinuousOnInterval (term i) a b := by
    have hi' : i ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    exact ((hu i (hi'.trans_lt hk)).mul (hv (k-i) ((Nat.sub_le _ _).trans_lt hk))).const_mul _
  have hACzero : AbsolutelyContinuousOnInterval (fun _ : ℝ => (0 : ℝ)) a b :=
    (contDiffOn_const : ContDiffOn ℝ 1 (fun _ : ℝ => (0 : ℝ)) (uIcc a b)).absolutelyContinuousOnInterval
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
  have huAE : ∀ᵐ x ∂μ, ∀ i ∈ Finset.range (k+1), HasDerivAt (u i) (u (i+1) x) x := by
    apply (eventually_all_finset (Finset.range (k+1))).mpr
    intro i hi
    have hi' : i < n := (Nat.le_of_lt_succ (Finset.mem_range.mp hi)).trans_lt hk
    filter_upwards [ae_restrict_of_ae (hu i hi').ae_differentiableAt,hDu i hi',ae_restrict_mem measurableSet_Ioc] with x hd he hx
    have hx' : x ∈ uIcc a b := uIoc_subset_uIcc (by simpa only [uIoc_of_le hab] using hx)
    exact he ▸ (hd hx').hasDerivAt
  have hvAE : ∀ᵐ x ∂μ, ∀ i ∈ Finset.range (k+1), HasDerivAt (v (k-i)) (v (k-i+1) x) x := by
    apply (eventually_all_finset (Finset.range (k+1))).mpr
    intro i _
    have hi' : k-i < n := (Nat.sub_le _ _).trans_lt hk
    filter_upwards [ae_restrict_of_ae (hv (k-i) hi').ae_differentiableAt,hDv (k-i) hi',ae_restrict_mem measurableSet_Ioc] with x hd he hx
    have hx' : x ∈ uIcc a b := uIoc_subset_uIcc (by simpa only [uIoc_of_le hab] using hx)
    exact he ▸ (hd hx').hasDerivAt
  filter_upwards [huAE,hvAE] with x hu' hv'
  have hSum := HasDerivAt.sum (u := Finset.range (k+1)) fun i hi =>
    ((hu' i hi).mul (hv' i hi)).const_mul (k.choose i : ℝ)
  have hFun : scalarPriceJetProduct u v k = ∑ i ∈ Finset.range (k+1), (fun y => (k.choose i : ℝ)*(u i y*v (k-i) y)) := by
    funext y
    simp only [scalarPriceJetProduct,Finset.sum_apply]
  calc
    deriv (scalarPriceJetProduct u v k) x =
        ∑ i ∈ Finset.range (k+1), (k.choose i : ℝ)*(u (i+1) x*v (k-i) x+u i x*v (k-i+1) x) := by
      rw [hFun]
      exact hSum.deriv
    _ = (∑ i ∈ Finset.range (k+1), (k.choose i : ℝ)*(u i x*v (k+1-i) x))+
        ∑ i ∈ Finset.range (k+1), (k.choose i : ℝ)*(u (i+1) x*v (k-i) x) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      have hi' := Finset.mem_range.mp hi
      rw [show k+1-i = k-i+1 by omega]
      ring
    _ = scalarPriceJetProduct u v (k+1) x :=
      (Finset.sum_choose_succ_mul (fun i l => u i x*v l x) k).symm

end DufetelleMath.Analysis
