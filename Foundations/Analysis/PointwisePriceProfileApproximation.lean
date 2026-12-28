/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.PartitionOfUnity
import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.Topology.EMetricSpace.Paracompact
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-! Convex approximation in time of bounded price profiles with pointwise time continuity. -/

open Filter Set
open scoped Topology ContDiff

set_option autoImplicit false
set_option Elab.async false

namespace DufetelleMath.Analysis

variable {Θ : Type*} [MetricSpace Θ]

private noncomputable def timeAverage (p : PartitionOfUnity Θ Θ univ) (t : Θ) (f : Θ → ℝ) : ℝ :=
  ∑ i ∈ p.finsupport t, p i t * f i

private theorem abs_timeAverage_le (p : PartitionOfUnity Θ Θ univ) (t : Θ) (f : Θ → ℝ) :
    |timeAverage p t f| ≤ timeAverage p t (fun i => |f i|) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  exact Finset.sum_le_sum fun i _ => by rw [abs_mul,abs_of_nonneg (p.nonneg i t)]

private theorem timeAverage_le (p : PartitionOfUnity Θ Θ univ) (t : Θ) (f : Θ → ℝ) {B : ℝ}
    (h : ∀ i ∈ p.finsupport t, f i ≤ B) : timeAverage p t f ≤ B := by
  refine (Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (h i hi) (p.nonneg i t)).trans ?_
  rw [← Finset.sum_mul,p.sum_finsupport (mem_univ t),one_mul]

private theorem timeAverage_bound (p : PartitionOfUnity Θ Θ univ) (t : Θ) (f : Θ → ℝ) {B : ℝ}
    (h : ∀ i, |f i| ≤ B) : |timeAverage p t f| ≤ B :=
  (abs_timeAverage_le p t f).trans (timeAverage_le p t _ (fun i _ => h i))

private theorem timeAverage_bound_pair (p : PartitionOfUnity Θ Θ univ) (t : Θ)
    (f g : Θ → ℝ) {B : ℝ} (h : ∀ i, |f i| + |g i| ≤ B) :
    |timeAverage p t f| + |timeAverage p t g| ≤ B := by
  refine (add_le_add (abs_timeAverage_le p t f) (abs_timeAverage_le p t g)).trans ?_
  have hb := timeAverage_le p t (fun i => |f i| + |g i|) (fun i _ => h i)
  simpa only [timeAverage,mul_add,Finset.sum_add_distrib] using hb

private theorem timeAverage_tendsto (p : ℕ → PartitionOfUnity Θ Θ univ)
    (hp : ∀ m : ℕ, (p m).IsSubordinate (fun t => Metric.ball t (1 / ((m : ℝ) + 1))))
    (f : Θ → ℝ) (hf : Continuous f) (t : Θ) :
    Tendsto (fun m => timeAverage (p m) t f) atTop (𝓝 (f t)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.mp (hf.continuousAt (x := t)) (ε/2) (half_pos hε)
  have he : ∀ᶠ m : ℕ in atTop, 1 / ((m : ℝ) + 1) < δ :=
    (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hδ))
  filter_upwards [he] with m hm
  have heq : timeAverage (p m) t f - f t = timeAverage (p m) t (fun i => f i - f t) := by
    simp only [timeAverage,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,
      (p m).sum_finsupport (mem_univ t),one_mul]
  rw [Real.dist_eq,heq]
  refine ((abs_timeAverage_le _ _ _).trans (timeAverage_le _ _ _ ?_)).trans_lt (half_lt_self hε)
  intro i hi
  have hi' : t ∈ Function.support ((p m) i) := ((p m).mem_finsupport t).mp hi
  have hb := hp m i (subset_tsupport _ hi')
  have hit : dist i t < δ := by rw [dist_comm]; exact (Metric.mem_ball.mp hb).trans hm
  exact (Real.dist_eq (f i) (f t)) ▸ (hd hit).le

private theorem exists_timeAverage_path (p : PartitionOfUnity Θ Θ univ)
    (ρ : Θ → ℝ → ℝ) (hc : ∀ t, Continuous (ρ t)) {r : ℝ} (h : ∀ t x, |ρ t x| ≤ r) :
    ∃ a : C(Θ,BoundedContinuousFunction ℝ ℝ),
      ∀ t x, a t x = timeAverage p t (fun i => ρ i x) := by
  let f (i : Θ) := BoundedContinuousFunction.ofNormedAddCommGroup (ρ i) (hc i) r
    (fun x => (Real.norm_eq_abs _).trans_le (h i x))
  let a : C(Θ,BoundedContinuousFunction ℝ ℝ) :=
    ⟨fun t => ∑ᶠ i, p i t • f i, p.continuous_finsum_smul (g := fun i _ => f i)
      (fun _ _ _ => continuousAt_const)⟩
  refine ⟨a,?_⟩
  intro t x
  let ev : BoundedContinuousFunction ℝ ℝ →L[ℝ] ℝ := BoundedContinuousFunction.evalCLM ℝ x
  change ev (∑ᶠ i, p i t • f i) = _
  rw [← p.sum_finsupport_smul_eq_finsum (x₀ := t) (fun i _ => f i),map_sum]
  rfl

private theorem timeAverage_iteratedDeriv (p : PartitionOfUnity Θ Θ univ) (t : Θ)
    (ρ : Θ → ℝ → ℝ) (d : ℕ)
    (hρ : ∀ k < d, ∀ i, Differentiable ℝ (iteratedDeriv k (ρ i))) :
    ∀ k ≤ d, iteratedDeriv k (fun x => timeAverage p t (fun i => ρ i x)) =
      fun x => timeAverage p t (fun i => iteratedDeriv k (ρ i) x) := by
  intro k hk
  induction k with
  | zero => simp only [iteratedDeriv_zero]
  | succ k ih =>
    rw [iteratedDeriv_succ,ih (Nat.le_of_succ_le hk)]
    funext x
    simp only [iteratedDeriv_succ,timeAverage]
    exact (HasDerivAt.fun_sum fun i _ => ((hρ k hk i x).hasDerivAt.const_mul (p i t))).deriv

private theorem continuous_pointwise_priceDerivative (f : Θ → ℝ → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (ht : ∀ x, Continuous (fun t => f t x)) (h : ∀ t, Differentiable ℝ (f t))
    (h' : ∀ t, Differentiable ℝ (deriv (f t))) (hB : ∀ t x, ‖deriv (deriv (f t)) x‖ ≤ M)
    (x : ℝ) : Continuous (fun t => deriv (f t) x) := by
  let δ (m : ℕ) := 1 / ((m : ℝ) + 1)
  let a (m : ℕ) (t : Θ) := (f t (x + δ m) - f t x) / δ m
  have hδ : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hlim : Tendsto (fun m => M*δ m) atTop (𝓝 0) := by
    simpa only [mul_zero] using hδ.const_mul M
  have hconv : TendstoUniformly a (fun t => deriv (f t) x) atTop := by
    refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
    filter_upwards [hlim.eventually (gt_mem_nhds hε)] with m hm
    intro t
    have hpos : 0 < δ m := by dsimp [δ]; positivity
    obtain ⟨z,hz,he⟩ := exists_deriv_eq_slope (f t) (show x < x+δ m by linarith)
      (h t).continuous.continuousOn (h t).differentiableOn
    rw [show x+δ m-x = δ m by ring] at he
    change deriv (f t) z = a m t at he
    rw [dist_eq_norm,← he]
    have hb := Convex.norm_image_sub_le_of_norm_deriv_le (s := (univ : Set ℝ))
      (fun y _ => h' t y) (fun y _ => hB t y) (convex_univ) (mem_univ z) (mem_univ x)
    refine (hb.trans (mul_le_mul_of_nonneg_left ?_ hM)).trans_lt hm
    rw [Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr hz.1.le)]
    linarith [hz.2]
  exact hconv.continuous (Eventually.frequently (Eventually.of_forall fun m =>
    ((ht (x+δ m)).sub (ht x)).div_const (δ m)))

/-- Uniform price derivative bounds give pointwise time continuity of all lower derivatives.
This requires no time continuity in the supremum norm on the price line. -/
theorem continuous_pointwise_iteratedPriceDerivative (ρ : Θ → ℝ → ℝ) (d : ℕ) {M : ℝ}
    (hM : 0 ≤ M) (ht : ∀ x, Continuous (fun t => ρ t x))
    (hρ : ∀ k < d, ∀ i, Differentiable ℝ (iteratedDeriv k (ρ i)))
    (hρB : ∀ k ≤ d, ∀ i x, ‖iteratedDeriv k (ρ i) x‖ ≤ M) :
    ∀ k < d, ∀ x, Continuous (fun t => iteratedDeriv k (ρ t) x) := by
  intro k hk
  induction k with
  | zero => simpa only [iteratedDeriv_zero] using ht
  | succ k ih =>
    have hk' : k < d := (Nat.lt_succ_self _).trans hk
    simp only [iteratedDeriv_succ]
    refine continuous_pointwise_priceDerivative (fun t => iteratedDeriv k (ρ t)) hM (ih hk') (hρ k hk') ?_ ?_
    · simpa only [iteratedDeriv_succ] using hρ (k+1) hk
    · simpa only [iteratedDeriv_succ] using hρB (k+2) hk

/-- Approximate a correlation continuous in time at each price by paths continuous in supremum norm.
All scalar bounds are preserved, including a separate first derivative budget. Pointwise
convergence holds for every derivative strictly below the top bounded order. -/
theorem exists_pointwiseCorrelationApproximation (ρ : Θ → ℝ → ℝ) (s : ℕ) {r R₀ M : ℝ}
    (hM : 0 ≤ M) (ht : ∀ x, Continuous (fun t => ρ t x))
    (hρb : ∀ t x, |ρ t x| ≤ r) (hρd : ∀ t x, |ρ t x| + |deriv (ρ t) x| ≤ R₀)
    (hρ : ∀ k < s+3, ∀ t, Differentiable ℝ (iteratedDeriv k (ρ t)))
    (hρB : ∀ k ≤ s+3, ∀ t x, ‖iteratedDeriv k (ρ t) x‖ ≤ M) :
    ∃ a : ℕ → C(Θ,BoundedContinuousFunction ℝ ℝ),
      (∀ t x, Tendsto (fun m => a m t x) atTop (𝓝 (ρ t x))) ∧
      (∀ m t x, |a m t x| ≤ r) ∧
      (∀ m t x, |a m t x| + |deriv (a m t : ℝ → ℝ) x| ≤ R₀) ∧
      (∀ m k, k < s+3 → ∀ t, Differentiable ℝ (iteratedDeriv k (a m t : ℝ → ℝ))) ∧
      (∀ m k, k ≤ s+3 → ∀ t x, ‖iteratedDeriv k (a m t : ℝ → ℝ) x‖ ≤ M) ∧
      (∀ m t, ContDiff ℝ (s+2 : ℕ) (a m t : ℝ → ℝ)) ∧
      (∀ k < s+3, ∀ t x, Tendsto (fun m => iteratedDeriv k (a m t : ℝ → ℝ) x) atTop
        (𝓝 (iteratedDeriv k (ρ t) x))) ∧
      (∀ L : ℝ, (∀ t x, |deriv (ρ t) x| ≤ L) → ∀ m t x, |deriv (a m t : ℝ → ℝ) x| ≤ L) := by
  have hpart (m : ℕ) : ∃ p : PartitionOfUnity Θ Θ univ,
      p.IsSubordinate (fun t => Metric.ball t (1 / ((m : ℝ)+1))) := by
    refine PartitionOfUnity.exists_isSubordinate isClosed_univ _ (fun _ => Metric.isOpen_ball) ?_
    exact fun t _ => mem_iUnion.mpr ⟨t,Metric.mem_ball_self (by positivity)⟩
  choose p hp using hpart
  have hc (t : Θ) : Continuous (ρ t) := by
    simpa only [iteratedDeriv_zero] using (hρ 0 (by omega) t).continuous
  choose a ha using fun m => exists_timeAverage_path (p m) ρ hc hρb
  have jet (m k : ℕ) (hk : k ≤ s+3) (t : Θ) :
      iteratedDeriv k (a m t : ℝ → ℝ) =
        fun x => timeAverage (p m) t (fun i => iteratedDeriv k (ρ i) x) := by
    rw [funext (ha m t)]
    exact timeAverage_iteratedDeriv (p m) t ρ (s+3) hρ k hk
  have first (m : ℕ) (t : Θ) : deriv (a m t : ℝ → ℝ) =
      fun x => timeAverage (p m) t (fun i => deriv (ρ i) x) := by
    simpa only [iteratedDeriv_one] using jet m 1 (by omega) t
  have hdiff (m k : ℕ) (hk : k < s+3) (t : Θ) :
      Differentiable ℝ (iteratedDeriv k (a m t : ℝ → ℝ)) := by
    rw [jet m k hk.le t]
    intro x
    exact (HasDerivAt.fun_sum (u := (p m).finsupport t) fun i _ =>
      ((hρ k hk i x).hasDerivAt.const_mul (p m i t))).differentiableAt
  refine ⟨a,?_,?_,?_,hdiff,?_,?_,?_,?_⟩
  · intro t x
    simp only [ha]
    exact timeAverage_tendsto p hp (fun i => ρ i x) (ht x) t
  · intro m t x
    rw [ha]
    exact timeAverage_bound (p m) t _ (fun i => hρb i x)
  · intro m t x
    rw [ha,first]
    exact timeAverage_bound_pair (p m) t _ _ (fun i => hρd i x)
  · intro m k hk t x
    rw [jet m k hk t,Real.norm_eq_abs]
    exact timeAverage_bound (p m) t _ (fun i => (Real.norm_eq_abs _).symm.trans_le (hρB k hk i x))
  · intro m t
    refine contDiff_nat_iff_iteratedDeriv.mpr ⟨?_,?_⟩
    · exact fun k hk => (hdiff m k (by omega) t).continuous
    · exact fun k hk => hdiff m k (by omega) t
  · intro k hk t x
    have hcont := continuous_pointwise_iteratedPriceDerivative ρ (s+3) hM ht hρ hρB k hk x
    simp only [fun m => jet m k hk.le t]
    exact timeAverage_tendsto p hp _ hcont t
  · intro L hL m t x
    rw [first]
    exact timeAverage_bound (p m) t _ (fun i => hL i x)

end DufetelleMath.Analysis
