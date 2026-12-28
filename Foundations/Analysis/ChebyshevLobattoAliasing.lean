/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

/-! Exact aliasing on the Lobatto grid, including the endpoints. -/

open Polynomial Polynomial.Chebyshev Set

set_option autoImplicit false

namespace DufetelleMath.Analysis

/-- A Chebyshev index is reduced modulo twice the degree and reflected into
the interpolation range. -/
def chebyshevLobattoFold (n k : ℕ) : ℕ :=
  min (k%(2*n)) (2*n-k%(2*n))

theorem chebyshevLobattoFold_le (n k : ℕ) :
    chebyshevLobattoFold n k ≤ n ∧ chebyshevLobattoFold n k ≤ k := by
  refine ⟨?_,(min_le_left _ _).trans (Nat.mod_le _ _)⟩
  unfold chebyshevLobattoFold
  omega

theorem chebyshevLobattoFold_of_le {n k : ℕ} (hn : 0 < n) (hk : k ≤ n) :
    chebyshevLobattoFold n k = k := by
  unfold chebyshevLobattoFold
  rw [Nat.mod_eq_of_lt (by omega : k < 2*n), min_eq_left (by omega)]

/-- Chebyshev polynomials with the original and folded index have identical
values at every Lobatto node. The same identity applies coordinatewise on
a tensor grid. -/
theorem chebyshevLobatto_eval_fold {n : ℕ} (hn : 0 < n) (j k : ℕ) :
    (T ℝ k).eval (Real.cos (j*Real.pi/n)) =
      (T ℝ (chebyshevLobattoFold n k)).eval (Real.cos (j*Real.pi/n)) := by
  rw [T_real_cos,T_real_cos]
  push_cast
  let r := k%(2*n)
  let m := k/(2*n)
  let θ := (j:ℝ)*Real.pi/n
  change Real.cos ((k:ℝ)*θ) = Real.cos ((min r (2*n-r):ℕ)*θ)
  have hnR : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hr : r < 2*n := Nat.mod_lt k (by omega)
  have hkm : r+(2*n)*m = k := Nat.mod_add_div k (2*n)
  have hPeriod : Real.cos ((k:ℝ)*θ) = Real.cos ((r:ℝ)*θ) := by
    have hc : (k:ℝ) = r+2*(n:ℝ)*m := by exact_mod_cast hkm.symm
    rw [hc,show ((r:ℝ)+2*n*m)*θ = r*θ+(m*j:ℕ)*(2*Real.pi) by
      dsimp only [θ]
      push_cast
      field_simp [hnR]]
    exact Real.cos_add_nat_mul_two_pi _ _
  rw [hPeriod]
  by_cases h : r ≤ 2*n-r
  · rw [min_eq_left h]
  · rw [min_eq_right (by omega : 2*n-r ≤ r)]
    have he : (((2*n-r:ℕ):ℝ))*θ = -((r:ℝ)*θ)+j*(2*Real.pi) := by
      rw [Nat.cast_sub hr.le]
      dsimp only [θ]
      push_cast
      field_simp [hnR]
      ring
    rw [he,Real.cos_add_nat_mul_two_pi,Real.cos_neg]

private theorem abs_chebyshev_eval_le_one {x : ℝ} (hx : x ∈ Icc (-1) 1) (k : ℕ) :
    |(T ℝ (k : ℤ)).eval x| ≤ 1 := by
  rw [← Real.cos_arccos hx.1 hx.2, T_real_cos]
  exact Real.abs_cos_le_one _

/-- The aliasing tail on the real interval is at most twice the
unaliased tail, in particular for Banach spaces of bounded operators. -/
theorem norm_chebyshevLobatto_alias_tail_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (coeff : ℕ → E) {p : ℕ} (hp : 0 < p) {q H : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q < 1)
    (hcoeff : ∀ k, ‖coeff k‖ ≤ 2*H*q^k) {x : ℝ} (hx : x ∈ Icc (-1) 1) :
    ‖(∑' k : ℕ, (T ℝ (k : ℤ)).eval x • coeff k) -
      (∑' k, (T ℝ (chebyshevLobattoFold p k : ℤ)).eval x • coeff k)‖ ≤
        4*H*q^(p+1)/(1-q) := by
  let exactMode (k : ℕ) : E := (T ℝ (k : ℤ)).eval x • coeff k
  let foldMode (k : ℕ) : E := (T ℝ (chebyshevLobattoFold p k : ℤ)).eval x • coeff k
  let difference (k : ℕ) : E := exactMode k - foldMode k
  have hBound (k j : ℕ) : ‖(T ℝ (j : ℤ)).eval x • coeff k‖ ≤ 2*H*q^k := by
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_right (abs_chebyshev_eval_le_one hx j) (norm_nonneg _)).trans
      (by simpa only [one_mul] using hcoeff k)
  have hg := summable_geometric_of_lt_one hq₀ hq₁
  have hsA : Summable exactMode :=
    Summable.of_norm_bounded (hg.mul_left (2*H)) (fun k => hBound k k)
  have hsB : Summable foldMode :=
    Summable.of_norm_bounded (hg.mul_left (2*H)) (fun k => hBound k (chebyshevLobattoFold p k))
  have hz (k : ℕ) (hk : k < p+1) : difference k = 0 := by
    simp only [difference, exactMode, foldMode, chebyshevLobattoFold_of_le hp (Nat.le_of_lt_succ hk), sub_self]
  have hD (k : ℕ) : ‖difference k‖ ≤ 4*H*q^k := by
    calc
      _ ≤ ‖exactMode k‖ + ‖foldMode k‖ := norm_sub_le _ _
      _ ≤ 2*H*q^k + 2*H*q^k := add_le_add (hBound k k) (hBound k _)
      _ = _ := by ring
  have hBoundTail (k : ℕ) : ‖difference (k+(p+1))‖ ≤ (4*H*q^(p+1))*q^k := by
    simpa only [Nat.add_comm k (p+1), pow_add, ← mul_assoc] using hD (k+(p+1))
  have hSumTail : Summable (fun k => ‖difference (k+(p+1))‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hBoundTail (hg.mul_left _)
  have hf : ∑ k ∈ Finset.range (p+1), difference k = 0 :=
    Finset.sum_eq_zero (fun k hk => hz k (Finset.mem_range.mp hk))
  change ‖(∑' k, exactMode k) - ∑' k, foldMode k‖ ≤ _
  rw [← hsA.tsum_sub hsB]
  change ‖∑' k, difference k‖ ≤ _
  rw [← (hsA.sub hsB).sum_add_tsum_nat_add (p+1), hf, zero_add]
  refine (norm_tsum_le_tsum_norm hSumTail).trans
    ((hSumTail.tsum_le_tsum hBoundTail (hg.mul_left _)).trans_eq ?_)
  rw [tsum_mul_left, tsum_geometric_of_lt_one hq₀ hq₁, div_eq_mul_inv]

/-- The folded series agrees with the original series at every Lobatto
node whenever both coefficient series converge. -/
theorem chebyshevLobatto_alias_series_at_node
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (coeff : ℕ → E) {p : ℕ} (hp : 0 < p) (j : ℕ) :
    (∑' k : ℕ, (T ℝ (k : ℤ)).eval (Real.cos (j*Real.pi/p)) • coeff k) =
      ∑' k, (T ℝ (chebyshevLobattoFold p k : ℤ)).eval (Real.cos (j*Real.pi/p)) • coeff k := by
  exact tsum_congr (fun k => congrArg (fun r : ℝ => r • coeff k) (chebyshevLobatto_eval_fold hp j k))

/-- The finite coefficient of a folded mode is the sum of all original
coefficients that alias to that mode. -/
noncomputable def chebyshevLobattoAliasedCoeff
    {E : Type*} [NormedAddCommGroup E] (p : ℕ) (coeff : ℕ → E) (i : Fin (p+1)) : E :=
  ∑' k, if chebyshevLobattoFold p k = i.val then coeff k else 0

/-- The folded series is a polynomial of degree at most `p` in the
Chebyshev basis, with the exact grouped coefficients. -/
theorem chebyshevLobatto_alias_eq_polynomial
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (p : ℕ) (coeff : ℕ → E) (hcoeff : Summable (fun k => ‖coeff k‖)) (x : ℝ) :
    (∑' k, (T ℝ (chebyshevLobattoFold p k : ℤ)).eval x • coeff k) =
      ∑ i : Fin (p+1), (T ℝ (i.val : ℤ)).eval x • chebyshevLobattoAliasedCoeff p coeff i := by
  let grouped (i : Fin (p+1)) (k : ℕ) : E :=
    if chebyshevLobattoFold p k = i.val then coeff k else 0
  let term (i : Fin (p+1)) (k : ℕ) : E := (T ℝ (i.val : ℤ)).eval x • grouped i k
  have hgroup (i : Fin (p+1)) : Summable (grouped i) := by
    refine Summable.of_norm_bounded hcoeff (fun k => ?_)
    by_cases hk : chebyshevLobattoFold p k = i.val <;> simp [grouped, hk]
  have hterm (i : Fin (p+1)) : Summable (term i) :=
    (hgroup i).const_smul ((T ℝ (i.val : ℤ)).eval x)
  have hexpand (k : ℕ) :
      (T ℝ (chebyshevLobattoFold p k : ℤ)).eval x • coeff k = ∑ i : Fin (p+1), term i k := by
    let i₀ : Fin (p+1) := ⟨chebyshevLobattoFold p k, Nat.lt_succ_of_le (chebyshevLobattoFold_le p k).1⟩
    rw [Finset.sum_eq_single i₀]
    · simp [i₀, term, grouped]
    · intro i _ hi
      have hne : chebyshevLobattoFold p k ≠ i.val := fun h => hi (Fin.ext h.symm)
      simp [term, grouped, hne]
    · simp
  calc
    _ = ∑' k, ∑ i : Fin (p+1), term i k := tsum_congr hexpand
    _ = ∑ i : Fin (p+1), ∑' k, term i k := Summable.tsum_finsetSum (fun i _ => hterm i)
    _ = _ := Finset.sum_congr rfl (fun i _ => (hgroup i).tsum_const_smul _)

end DufetelleMath.Analysis
