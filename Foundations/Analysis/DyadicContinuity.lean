/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Continuity from summable bounds on adjacent dyadic increments. -/

open Filter Set
open scoped Topology

set_option autoImplicit false

namespace DufetelleMath.Analysis

variable {E : Type*} [MetricSpace E]

private theorem dyadic_dist_neighbors {u : ℕ → E} {N : ℕ} {a : ℝ} (ha : 0 ≤ a)
    (hu : ∀ k, k < N → dist (u k) (u (k+1)) ≤ a)
    {k l : ℕ} (hk : k ≤ N) (hl : l ≤ N) (hkl : k ≤ l+1) (hlk : l ≤ k+1) :
    dist (u k) (u l) ≤ a := by
  rcases lt_trichotomy k l with h | h | h
  · rw [show l = k+1 by omega]
    exact hu k (h.trans_le hl)
  · rw [h,dist_self]
    exact ha
  · rw [dist_comm,show k = l+1 by omega]
    exact hu l (h.trans_le hk)

private theorem dyadic_floor_neighbor {x y : ℝ} (hx : 0 ≤ x) (h : x-y < 1) :
    ⌊x⌋₊ ≤ ⌊y⌋₊ + 1 := by
  apply Nat.le_of_lt_succ
  rw [Nat.floor_lt hx]
  push_cast
  linarith only [Nat.lt_floor_add_one y,h]

private theorem dyadic_floor_double {x : ℝ} (hx : 0 ≤ x) :
    2 * ⌊x⌋₊ ≤ ⌊2*x⌋₊ ∧ ⌊2*x⌋₊ ≤ 2 * ⌊x⌋₊ + 1 := by
  have hx' : 0 ≤ 2*x := by positivity
  constructor
  · rw [Nat.le_floor_iff hx']
    push_cast
    exact mul_le_mul_of_nonneg_left (Nat.floor_le hx) (by norm_num)
  · apply Nat.le_of_lt_succ
    rw [Nat.floor_lt hx']
    push_cast
    linarith only [Nat.lt_floor_add_one x]

private theorem dyadic_index_le {T t : ℝ} (hT : 0 < T) (ht : t ≤ T) (n : ℕ) :
    ⌊t * (2 : ℝ)^n / T⌋₊ ≤ 2^n := by
  apply Nat.floor_le_of_le
  push_cast
  rw [div_le_iff₀ hT,mul_comm _ T]
  exact mul_le_mul_of_nonneg_right ht (by positivity)

variable [CompleteSpace E]

/-- Summable refinement errors give a uniform tail estimate. A vanishing
bound for local oscillations then suffices for continuity of the limit. -/
private theorem continuous_limit_of_summable_steps (s : Set ℝ) (u : ℕ → ℝ → E)
    (d : ℕ → ℝ) (hd : Summable d)
    (href : ∀ᶠ n in atTop, ∀ t ∈ s, dist (u n t) (u (n+1) t) ≤ d (n+1))
    (hloc : ∀ᶠ n in atTop, ∀ t ∈ s, ∀ᶠ x in 𝓝[s] t, dist (u n x) (u n t) ≤ d n) :
    ∃ g : ℝ → E, ContinuousOn g s ∧ ∀ t ∈ s, Tendsto (fun n => u n t) atTop (𝓝 (g t)) := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 href
  have hstep (n : ℕ) (hn : N ≤ n) (t : ℝ) (ht : t ∈ s) (k : ℕ) :
      dist (u (k+n) t) (u (k.succ+n) t) ≤ d (k+(n+1)) := by
    simpa only [Nat.succ_add,Nat.add_succ] using
      hN (k+n) (hn.trans (Nat.le_add_left _ _)) t ht
  have hs (n : ℕ) : Summable (fun k => d (k+(n+1))) := (summable_nat_add_iff (n+1)).mpr hd
  let _ : Nonempty E := ⟨u 0 0⟩
  let g (t : ℝ) := limUnder atTop (fun n => u n t)
  have hg (t : ℝ) (ht : t ∈ s) : Tendsto (fun n => u n t) atTop (𝓝 (g t)) := by
    apply tendsto_nhds_limUnder
    have hc : CauchySeq (fun k => u (k+N) t) :=
      cauchySeq_of_dist_le_of_summable _ (hstep N le_rfl t ht) (hs N)
    obtain ⟨z,hz⟩ := cauchySeq_tendsto_of_complete hc
    exact ⟨z,(tendsto_add_atTop_iff_nat N).mp hz⟩
  have htail (n : ℕ) (hn : N ≤ n) (t : ℝ) (ht : t ∈ s) :
      dist (u n t) (g t) ≤ ∑' k, d (k+(n+1)) := by
    have hl := (tendsto_add_atTop_iff_nat n).mpr (hg t ht)
    simpa only [zero_add] using
      dist_le_tsum_of_dist_le_of_tendsto₀ _ (hstep n hn t ht) (hs n) hl
  have htend : Tendsto (fun n => ∑' k, d (k+(n+1))) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat 1).mpr (tendsto_sum_nat_add d)
  refine ⟨g,Metric.continuousOn_iff'.mpr ?_,hg⟩
  intro t ht ε hε
  have he : 0 < ε/3 := by positivity
  obtain ⟨n,hn,h₁,h₂,h₃⟩ := ((eventually_ge_atTop N).and (hloc.and
    ((hd.tendsto_atTop_zero.eventually (gt_mem_nhds he)).and
      (htend.eventually (gt_mem_nhds he))))).exists
  filter_upwards [self_mem_nhdsWithin,h₁ t ht] with x hx hxt
  have h₄ := (htail n hn x hx).trans_lt h₃
  have h₅ := (htail n hn t ht).trans_lt h₃
  rw [dist_comm] at h₄
  apply (dist_triangle4 (g x) (u n x) (u n t) (g t)).trans_lt
  linarith only [h₄,hxt.trans_lt h₂,h₅]

/-- If all adjacent increments on sufficiently fine dyadic grids of [0,T]
are bounded at each level by a summable sequence, the values at the left
dyadic approximations converge to a continuous path on the closed interval. -/
theorem exists_continuousOn_of_dyadic_increments {T : ℝ} (hT : 0 < T)
    (f : ℝ → E) (d : ℕ → ℝ) (hd₀ : ∀ n, 0 ≤ d n) (hd : Summable d)
    (hstep : ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, k < 2^n →
      dist (f (T*(k : ℝ)/(2 : ℝ)^n)) (f (T*((k : ℝ)+1)/(2 : ℝ)^n)) ≤ d n) :
    ∃ g : ℝ → E, ContinuousOn g (Icc 0 T) ∧ ∀ t ∈ Icc 0 T,
      Tendsto (fun n : ℕ => f (T*(⌊t*(2 : ℝ)^n/T⌋₊ : ℝ)/(2 : ℝ)^n)) atTop (𝓝 (g t)) := by
  let u (n k : ℕ) := f (T*(k : ℝ)/(2 : ℝ)^n)
  let c (n : ℕ) (t : ℝ) := t*(2 : ℝ)^n/T
  have hc (n : ℕ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ c n t :=
    div_nonneg (mul_nonneg ht (by positivity)) hT.le
  have hu : ∀ᶠ n in atTop, ∀ k : ℕ, k < 2^n → dist (u n k) (u n (k+1)) ≤ d n := by
    simpa only [u,Nat.cast_add,Nat.cast_one] using hstep
  have hmatch (n k : ℕ) : u n k = u (n+1) (2*k) := by
    apply congrArg f
    rw [pow_succ]
    push_cast
    ring
  refine continuous_limit_of_summable_steps (Icc 0 T) (fun n t => u n ⌊c n t⌋₊) d hd ?_ ?_
  · filter_upwards [(tendsto_add_atTop_nat 1).eventually hu] with n hn
    intro t ht
    have hc' : c (n+1) t = 2*c n t := by unfold c; rw [pow_succ]; ring
    have hk : 2 * ⌊c n t⌋₊ ≤ ⌊c (n+1) t⌋₊ ∧ ⌊c (n+1) t⌋₊ ≤ 2 * ⌊c n t⌋₊ + 1 := by
      rw [hc']
      exact dyadic_floor_double (hc n ht.1)
    have htop : ⌊c (n+1) t⌋₊ ≤ 2^(n+1) := dyadic_index_le hT ht.2 (n+1)
    rw [hmatch n]
    exact dyadic_dist_neighbors (hd₀ (n+1)) hn (hk.1.trans htop) htop
      (hk.1.trans (Nat.le_succ _)) hk.2
  · filter_upwards [hu] with n hn
    intro t ht
    have hcont : Continuous (c n) := (continuous_id.mul continuous_const).div_const T
    have hnear : ∀ᶠ x in 𝓝[Icc 0 T] t, dist (c n x) (c n t) < 1 :=
      Metric.continuousWithinAt_iff'.mp hcont.continuousWithinAt 1 zero_lt_one
    filter_upwards [self_mem_nhdsWithin,hnear] with x hx hxt
    rw [Real.dist_eq] at hxt
    exact dyadic_dist_neighbors (hd₀ n) hn (dyadic_index_le hT hx.2 n)
      (dyadic_index_le hT ht.2 n) (dyadic_floor_neighbor (hc n hx.1) (lt_of_abs_lt hxt))
      (dyadic_floor_neighbor (hc n ht.1) (lt_of_abs_lt ((abs_sub_comm _ _).trans_lt hxt)))

end DufetelleMath.Analysis
