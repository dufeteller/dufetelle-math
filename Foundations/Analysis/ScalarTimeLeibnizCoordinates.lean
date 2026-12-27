/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.PointwiseScalarTimeProductPair
import Foundations.Analysis.WeakScalarPriceJetLeibniz
import Foundations.Analysis.TwoWeightLeibnizBudget

/-! Simultaneous strong and square-time representatives of scalar Leibniz jets. -/

open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace DufetelleMath.Analysis

variable {μ : Measure ℝ} {T : ℝ} (hT : 0 ≤ T)
local notation "A" => BoundedContinuousFunction ℝ ℝ
local notation "E" => (Lp ℝ 2 μ : Type)
local notation "Θ" => Icc (0 : ℝ) T
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "P" => C(Θ,E)
local notation "Q" => (Lp E 2 τ : Type)

/-- The lower derivatives have a bounded price representative. At the
last two orders of the square-time jet either input may carry the high derivative. -/
theorem exists_scalarTimeLeibnizCoordinates {s : ℕ} (hs : 2 ≤ s)
    (u v : ℕ → P) (U V : ℕ → Q) (a b : ℕ → Θ → A)
    {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    (haB : ∀ i t, ‖a i t‖ ≤ B) (hbB : ∀ i t, ‖b i t‖ ≤ C)
    (haCont : ∀ i x, Continuous (fun t => a i t x)) (hbCont : ∀ i x, Continuous (fun t => b i t x))
    (hu : ∀ i ≤ s, ‖u i‖ ≤ B) (hv : ∀ i ≤ s, ‖v i‖ ≤ C)
    (hU : ∀ i ≤ s+1, ‖U i‖ ≤ B) (hV : ∀ i ≤ s+1, ‖V i‖ ≤ C)
    (huRep : ∀ i < s, ∀ t, a i t =ᵐ[μ] u i t) (hvRep : ∀ i < s, ∀ t, b i t =ᵐ[μ] v i t)
    (hURep : ∀ i ≤ s, (fun t => u i (clampTimeInterval hT t)) =ᵐ[τ] U i)
    (hVRep : ∀ i ≤ s, (fun t => v i (clampTimeInterval hT t)) =ᵐ[τ] V i) :
    ∃ (c : ℕ → P) (f : ℕ → Q),
      (∀ k ≤ s, ‖c k‖ ≤ (2 : ℝ)^k*(B*C)) ∧ (∀ k ≤ s+1, ‖f k‖ ≤ (2 : ℝ)^k*(B*C)) ∧
      (∀ k ≤ s, ∀ t, c k t =ᵐ[μ] scalarPriceJetProduct (fun i x => u i t x) (fun i x => v i t x) k) ∧
      (∀ k ≤ s+1, ∀ᵐ t ∂τ, f k t =ᵐ[μ] scalarPriceJetProduct (fun i x => U i t x) (fun i x => V i t x) k) ∧
      (∀ k ≤ s, (fun t => c k (clampTimeInterval hT t)) =ᵐ[τ] f k) := by
  let p (i j : ℕ) : P := if i < s then pointwiseScalarTimeProduct (a i) (haB i) (haCont i) (v j)
    else pointwiseScalarTimeProduct (b j) (hbB j) (hbCont j) (u i)
  let q (i j : ℕ) : Q := if i < s then pointwiseScalarBochnerProduct hT (a i) (haB i) (haCont i) (V j)
    else pointwiseScalarBochnerProduct hT (b j) (hbB j) (hbCont j) (U i)
  let c (k : ℕ) : P := ∑ i ∈ Finset.range (k+1), (k.choose i : ℝ) • p i (k-i)
  let f (k : ℕ) : Q := ∑ i ∈ Finset.range (k+1), (k.choose i : ℝ) • q i (k-i)
  have norm_p (k i : ℕ) (hk : k ≤ s) (hi : i ≤ k) : ‖p i (k-i)‖ ≤ B*C := by
    by_cases h : i < s
    · rw [show p i (k-i) = _ from ite_eq_left h]
      exact (norm_pointwiseScalarTimeProduct_le _ hB _ _ _).trans
        (mul_le_mul_of_nonneg_left (hv _ ((Nat.sub_le _ _).trans hk)) hB)
    · rw [show p i (k-i) = _ from ite_eq_right h]
      exact (norm_pointwiseScalarTimeProduct_le _ hC _ _ _).trans
        ((mul_le_mul_of_nonneg_left (hu i (hi.trans hk)) hC).trans_eq (mul_comm C B))
  have norm_q (k i : ℕ) (hk : k ≤ s+1) (hi : i ≤ k) : ‖q i (k-i)‖ ≤ B*C := by
    by_cases h : i < s
    · rw [show q i (k-i) = _ from ite_eq_left h]
      exact (norm_pointwiseScalarBochnerProduct_le hT _ _ _ _).trans
        (mul_le_mul_of_nonneg_left (hV _ ((Nat.sub_le _ _).trans hk)) hB)
    · rw [show q i (k-i) = _ from ite_eq_right h]
      exact (norm_pointwiseScalarBochnerProduct_le hT _ _ _ _).trans
        ((mul_le_mul_of_nonneg_left (hU i (hi.trans hk)) hC).trans_eq (mul_comm C B))
  have sum_bound {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
      (k : ℕ) (r : ℕ → Y) (hr : ∀ i ≤ k, ‖r i‖ ≤ B*C) :
      ‖∑ i ∈ Finset.range (k+1), (k.choose i : ℝ) • r i‖ ≤ (2 : ℝ)^k*(B*C) := by
    have H (i : ℕ) (hi : i ∈ Finset.range (k+1)) :
        ‖(k.choose i : ℝ) • r i‖ ≤ (k.choose i : ℝ)*(B*C) := by
      rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ (k.choose i : ℝ))]
      exact mul_le_mul_of_nonneg_left (hr _ (Nat.le_of_lt_succ (Finset.mem_range.mp hi))) (by positivity)
    have he : (∑ i ∈ Finset.range (k+1), (k.choose i : ℝ)) = (2 : ℝ)^k := by
      exact_mod_cast Nat.sum_range_choose k
    exact (norm_sum_le _ _).trans ((Finset.sum_le_sum H).trans_eq (by rw [← Finset.sum_mul,he]))
  have hp (k i : ℕ) (hk : k ≤ s) (hi : i ≤ k) (t : Θ) :
      p i (k-i) t =ᵐ[μ] fun x => u i t x*v (k-i) t x := by
    by_cases h : i < s
    · rw [show p i (k-i) = _ from ite_eq_left h]
      exact (pointwiseScalarTimeProduct_ae _ _ _ _ t).trans ((huRep i h t).mono
        fun x hx => congrArg (·*v (k-i) t x) hx)
    · rw [show p i (k-i) = _ from ite_eq_right h]
      exact (pointwiseScalarTimeProduct_ae _ _ _ _ t).trans ((hvRep (k-i) (by omega) t).mono
        fun x hx => (congrArg (·*u i t x) hx).trans (mul_comm _ _))
  have hq (k i : ℕ) (hk : k ≤ s+1) (hi : i ≤ k) :
      ∀ᵐ t ∂τ, q i (k-i) t =ᵐ[μ] fun x => U i t x*V (k-i) t x := by
    by_cases h : i < s
    · rw [show q i (k-i) = _ from ite_eq_left h]
      filter_upwards [pointwiseScalarBochnerProduct_ae hT (a i) (haB i) (haCont i) (V (k-i)),hURep i h.le] with t ht he
      have he' : u i (clampTimeInterval hT t) = U i t := he
      have hA : a i (clampTimeInterval hT t) =ᵐ[μ] U i t :=
        (huRep i h (clampTimeInterval hT t)).mono fun x hx =>
          hx.trans (congrArg (fun z : E => z x) he')
      exact ht.trans (hA.mono fun x hx => congrArg (·*V (k-i) t x) hx)
    · rw [show q i (k-i) = _ from ite_eq_right h]
      have hj : k-i < s := by omega
      filter_upwards [pointwiseScalarBochnerProduct_ae hT (b (k-i)) (hbB _) (hbCont _) (U i),hVRep _ hj.le] with t ht he
      have he' : v (k-i) (clampTimeInterval hT t) = V (k-i) t := he
      have hA : b (k-i) (clampTimeInterval hT t) =ᵐ[μ] V (k-i) t :=
        (hvRep _ hj (clampTimeInterval hT t)).mono fun x hx =>
          hx.trans (congrArg (fun z : E => z x) he')
      exact ht.trans (hA.mono fun x hx => (congrArg (·*U i t x) hx).trans (mul_comm _ _))
  have hMatch (k i : ℕ) (hk : k ≤ s) (hi : i ≤ k) :
      (fun t => p i (k-i) (clampTimeInterval hT t)) =ᵐ[τ] q i (k-i) := by
    by_cases h : i < s
    · simp only [p,q,ite_eq_left h]
      exact pointwiseScalarTimeProduct_bochner_ae hT _ _ _ _ _ (hVRep _ ((Nat.sub_le _ _).trans hk))
    · simp only [p,q,ite_eq_right h]
      exact pointwiseScalarTimeProduct_bochner_ae hT _ _ _ _ _ (hURep _ (hi.trans hk))
  refine ⟨c,f,fun k hk => sum_bound (Y := P) k (fun i => p i (k-i)) (fun i hi => norm_p k i hk hi),
    fun k hk => sum_bound (Y := Q) k (fun i => q i (k-i)) (fun i hi => norm_q k i hk hi),?_,?_,?_⟩
  · intro k hk t
    let r (i : ℕ) : E := (k.choose i : ℝ) • p i (k-i) t
    have he (i : ℕ) (hi : i ∈ Finset.range (k+1)) :
        r i =ᵐ[μ] fun x => (k.choose i : ℝ)*(u i t x*v (k-i) t x) := by
      filter_upwards [Lp.coeFn_smul (k.choose i : ℝ) (p i (k-i) t),hp k i hk (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) t] with x h₀ h₁
      exact h₀.trans (congrArg ((k.choose i : ℝ)* ·) h₁)
    have hSum : c k t = ∑ i ∈ Finset.range (k+1), r i := by
      simp only [c,r,ContinuousMap.sum_apply,ContinuousMap.smul_apply]
    rw [hSum]
    filter_upwards [Lp.coeFn_fun_finsetSum (Finset.range (k+1)) r,(eventually_all_finset _).mpr he] with x hx hx'
    exact hx.trans (Finset.sum_congr rfl fun i hi => hx' i hi)
  · intro k hk
    let r (i : ℕ) : Q := (k.choose i : ℝ) • q i (k-i)
    have he (i : ℕ) (hi : i ∈ Finset.range (k+1)) :
        ∀ᵐ t ∂τ, r i t =ᵐ[μ] fun x => (k.choose i : ℝ)*(U i t x*V (k-i) t x) := by
      filter_upwards [Lp.coeFn_smul (k.choose i : ℝ) (q i (k-i)),hq k i hk (Nat.le_of_lt_succ (Finset.mem_range.mp hi))] with t h₀ h₁
      have hm : r i t = (k.choose i : ℝ) • q i (k-i) t := h₀
      rw [hm]
      filter_upwards [Lp.coeFn_smul (k.choose i : ℝ) (q i (k-i) t),h₁] with x h₂ h₃
      exact h₂.trans (congrArg ((k.choose i : ℝ)* ·) h₃)
    filter_upwards [Lp.coeFn_fun_finsetSum (Finset.range (k+1)) r,(eventually_all_finset _).mpr he] with t ht ht'
    change (∑ i ∈ Finset.range (k+1), r i) t =ᵐ[μ] _
    rw [ht]
    filter_upwards [Lp.coeFn_fun_finsetSum (Finset.range (k+1)) (fun i => r i t),
      (eventually_all_finset _).mpr ht'] with x hx hx'
    exact hx.trans (Finset.sum_congr rfl fun i hi => hx' i hi)
  · intro k hk
    let r (i : ℕ) : Q := (k.choose i : ℝ) • q i (k-i)
    have he (i : ℕ) (hi : i ∈ Finset.range (k+1)) :
        ∀ᵐ t ∂τ, (k.choose i : ℝ) • p i (k-i) (clampTimeInterval hT t) = r i t := by
      filter_upwards [hMatch k i hk (Nat.le_of_lt_succ (Finset.mem_range.mp hi)),
        Lp.coeFn_smul (k.choose i : ℝ) (q i (k-i))] with t ht ht'
      exact (congrArg ((k.choose i : ℝ) • ·) ht).trans ht'.symm
    filter_upwards [Lp.coeFn_fun_finsetSum (Finset.range (k+1)) r,(eventually_all_finset _).mpr he] with t ht ht'
    have hSum : c k (clampTimeInterval hT t) = ∑ i ∈ Finset.range (k+1), (k.choose i : ℝ) • p i (k-i) (clampTimeInterval hT t) := by
      simp only [c,ContinuousMap.sum_apply,ContinuousMap.smul_apply]
    exact hSum.trans ((Finset.sum_congr rfl fun i hi => ht' i hi).trans ht.symm)

end DufetelleMath.Analysis
