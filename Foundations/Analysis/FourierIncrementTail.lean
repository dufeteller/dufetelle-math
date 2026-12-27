/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Tactic

/-! Geometric truncation over the two independent increment
frequencies of the affine two-fixing transform. -/

open scoped ENNReal

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace DufetelleMath.Analysis

private theorem tsum_nat_geometric_tail (q : ℝ≥0∞) (N : ℕ) :
    (∑' n : ℕ, if N ≤ n then q^n else 0) = q^N*(1-q)⁻¹ := by
  let e : ℕ ≃ Set.Ici N :=
    { toFun := fun n => ⟨n+N,Nat.le_add_left N n⟩
      invFun := fun n => n.val-N
      left_inv := fun n => Nat.add_sub_cancel n N
      right_inv := fun n => Subtype.ext (Nat.sub_add_cancel n.property) }
  calc
    _ = ∑' n : Set.Ici N, q^n.val := by
      rw [tsum_subtype]
      apply tsum_congr
      intro n
      simp only [Set.indicator,Set.mem_Ici]
    _ = ∑' n : ℕ, q^(n+N) := (e.tsum_eq (fun n => q^n.val)).symm
    _ = _ := by
      simp only [pow_add,ENNReal.tsum_mul_right,ENNReal.tsum_geometric]
      rw [mul_comm]

private theorem int_natAbs_negative_succ (n : ℕ) :
    (-(n+1):ℤ).natAbs = n+1 := by
  rw [Int.natAbs_neg,← Nat.cast_succ,Int.natAbs_natCast]

/-- The sum of both sides of the integer geometric profile. -/
theorem tsum_int_geometric_natAbs (q : ℝ≥0∞) :
    (∑' n : ℤ, q^n.natAbs) = (1+q)*(1-q)⁻¹ := by
  rw [tsum_of_nat_of_neg_add_one ENNReal.summable ENNReal.summable]
  simp only [Int.natAbs_natCast,int_natAbs_negative_succ,ENNReal.tsum_geometric,
    ENNReal.tsum_geometric_add_one,add_mul,one_mul]

/-- The symmetric integer tail outside radius N. -/
theorem tsum_int_geometric_natAbs_tail (q : ℝ≥0∞) (N : ℕ) :
    (∑' n : ℤ, if N < n.natAbs then q^n.natAbs else 0) = 2*q^(N+1)*(1-q)⁻¹ := by
  rw [tsum_of_nat_of_neg_add_one ENNReal.summable ENNReal.summable]
  simp only [Int.natAbs_natCast,int_natAbs_negative_succ]
  have hn (n : ℕ) : (if N < n+1 then q^(n+1) else 0) =
      (if N ≤ n then q^n else 0)*q := by
    have e : N<n+1 ↔ N≤n := by omega
    by_cases h : N ≤ n <;> simp [e,h,pow_succ]
  have hL : (∑' n : ℕ, if N < n then q^n else 0) = q^(N+1)*(1-q)⁻¹ :=
    tsum_nat_geometric_tail q (N+1)
  have hR : (∑' n : ℕ, if N < n+1 then q^(n+1) else 0) = q^N*(1-q)⁻¹*q := by
    simp_rw [hn]
    rw [ENNReal.tsum_mul_right,tsum_nat_geometric_tail]
  rw [hL,hR]
  rw [pow_succ]
  ring

/-- A square cutoff on increment frequencies has the geometric
tail used for a two-fixing payoff with coefficient bound 2 and
one-cell transform envelope C. For fixing frequencies (n,m),
the increment-frequency pair is (n+m,m). -/
theorem tsum_twoFixing_increment_geometric_tail (q C : ℝ≥0∞) (N : ℕ) :
    (∑' p : ℤ × ℤ,
      if N < p.1.natAbs ∨ N < p.2.natAbs then 2*C^2*q^(p.1.natAbs+p.2.natAbs) else 0) ≤
      8*C^2*(1+q)*q^(N+1)*((1-q)⁻¹)^2 := by
  let a := fun k : ℤ => q^k.natAbs
  let b := fun k : ℤ => if N < k.natAbs then q^k.natAbs else 0
  have h (p : ℤ × ℤ) :
      (if N < p.1.natAbs ∨ N < p.2.natAbs then 2*C^2*q^(p.1.natAbs+p.2.natAbs) else 0) ≤
        2*C^2*(b p.1*a p.2+a p.1*b p.2) := by
    by_cases hk : N < p.1.natAbs <;> by_cases hm : N < p.2.natAbs
    · simp only [hk,hm,true_or,ite_true,pow_add,a,b]
      exact mul_le_mul_of_nonneg_left le_self_add zero_le
    · simp [hk,hm,a,b,pow_add,mul_assoc]
    · simp [hk,hm,a,b,pow_add,mul_assoc]
    · simp [hk,hm,a,b]
  refine (ENNReal.tsum_le_tsum h).trans_eq ?_
  rw [ENNReal.tsum_mul_left,ENNReal.tsum_add]
  simp_rw [ENNReal.tsum_prod',ENNReal.tsum_mul_left,ENNReal.tsum_mul_right]
  dsimp only [a,b]
  rw [tsum_int_geometric_natAbs,tsum_int_geometric_natAbs_tail]
  ring

/-- Two fixing frequencies become two cell-increment frequencies via an
integer bijection. -/
def twoFixingIncrementFrequencies : (ℤ × ℤ) ≃ (ℤ × ℤ) :=
  { toFun := fun p => (p.1+p.2,p.2)
    invFun := fun p => (p.1-p.2,p.2)
    left_inv := fun _ => Prod.ext (add_sub_cancel_right _ _) rfl
    right_inv := fun _ => Prod.ext (sub_add_cancel _ _) rfl }

/-- A square with radius twice as large in fixing coordinates can be bounded
by the tail in increment coordinates. -/
theorem tsum_twoFixing_fixing_geometric_tail (q C : ℝ≥0∞) (N : ℕ) :
    (∑' p : ℤ × ℤ,
      if 2*N < p.1.natAbs ∨ 2*N < p.2.natAbs then
        2*C^2*q^((p.1+p.2).natAbs+p.2.natAbs) else 0) ≤
      8*C^2*(1+q)*q^(N+1)*((1-q)⁻¹)^2 := by
  let f := fun p : ℤ × ℤ => if N < p.1.natAbs ∨ N < p.2.natAbs then
    2*C^2*q^(p.1.natAbs+p.2.natAbs) else 0
  refine (ENNReal.tsum_le_tsum (g := fun p => f (twoFixingIncrementFrequencies p)) ?_).trans ?_
  · intro p
    have hh : 2*N < p.1.natAbs ∨ 2*N < p.2.natAbs →
        N < (p.1+p.2).natAbs ∨ N < p.2.natAbs := by
      intro h
      by_contra! h'
      have hTriangle : p.1.natAbs ≤ (p.1+p.2).natAbs+p.2.natAbs := by
        simpa only [add_neg_cancel_right,Int.natAbs_neg] using Int.natAbs_add_le (p.1+p.2) (-p.2)
      omega
    split_ifs with h
    · simp [f,twoFixingIncrementFrequencies,hh h]
    · exact zero_le
  · rw [twoFixingIncrementFrequencies.tsum_eq f]
    exact tsum_twoFixing_increment_geometric_tail q C N

/-- Beyond a square in fixing coordinates there can be an entire diagonal
of the same magnitude. This lower bound concerns the geometric envelope,
before any extra information about the payoff coefficients. -/
theorem fixing_geometric_tail_envelope_lower (q C : ℝ≥0∞) (N : ℕ) :
    ((N+2:ℕ):ℝ≥0∞)*(2*C^2*q^(N+1)) ≤
      ∑' p : ℤ × ℤ, if N < p.1.natAbs ∨ N < p.2.natAbs then
        2*C^2*q^((p.1+p.2).natAbs+p.2.natAbs) else 0 := by
  let e : ℕ ↪ ℤ × ℤ :=
    ⟨fun k => ((N+1:ℕ),-(k:ℤ)),fun k l h => by
      have hh := congrArg Prod.snd h
      exact Int.ofNat_inj.mp (neg_injective hh)⟩
  let f := fun p : ℤ × ℤ => if N < p.1.natAbs ∨ N < p.2.natAbs then
    2*C^2*q^((p.1+p.2).natAbs+p.2.natAbs) else 0
  have hEq (k : ℕ) (hk : k ∈ Finset.range (N+2)) : f (e k) = 2*C^2*q^(N+1) := by
    have hk' : (k : ℤ) ≤ ((N+1:ℕ):ℤ) := by
      have h := Finset.mem_range.mp hk
      omega
    change (if N < ((N+1:ℕ):ℤ).natAbs ∨ N < (-(k:ℤ)).natAbs then
      2*C^2*q^((((N+1:ℕ):ℤ)+(-(k:ℤ))).natAbs+(-(k:ℤ)).natAbs) else 0) = _
    rw [Int.natAbs_natCast,ite_eq_left (Or.inl (Nat.lt_succ_self N)), Int.natAbs_neg,
      Int.natAbs_natCast, ← sub_eq_add_neg, ← Int.ofNat_sub (by exact_mod_cast hk'), Int.natAbs_natCast]
    rw [Nat.sub_add_cancel (by exact_mod_cast hk')]
  change _ ≤ ∑' p, f p
  calc
    _ = ∑ k ∈ Finset.range (N+2), 2*C^2*q^(N+1) := by
      rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    _ = ∑ p ∈ (Finset.range (N+2)).map e, f p := by
      rw [Finset.sum_map]
      exact Finset.sum_congr rfl fun k hk => (hEq k hk).symm
    _ ≤ _ := ENNReal.sum_le_tsum _

end DufetelleMath.Analysis
