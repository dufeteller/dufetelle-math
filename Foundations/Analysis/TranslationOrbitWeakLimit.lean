/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.TranslationOrbitIteratedDerivative
import Foundations.Analysis.TranslationGeneratorBound
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.HahnBanach
open Filter Set
open scoped Topology ContDiff

set_option autoImplicit false

namespace DufetelleMath.Analysis

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private theorem weakLimit_mem_closedConvex {s : Set X} (hs : IsClosed s) (hv : Convex ℝ s)
    {u : ℕ → X} {x : X} (hu : ∀ i, u i ∈ s)
    (h : ∀ L : X →L[ℝ] ℝ, Tendsto (fun i => L (u i)) atTop (𝓝 (L x))) : x ∈ s := by
  by_contra hn
  obtain ⟨L, c, hl, hlt⟩ := geometric_hahn_banach_closed_point hv hs hn
  exact hlt.not_ge (le_of_tendsto (h L) (Eventually.of_forall fun i => (hl _ (hu i)).le))

private theorem weakLimit_pair {u v : ℕ → X} {x y : X}
    (hu : ∀ L : X →L[ℝ] ℝ, Tendsto (fun i => L (u i)) atTop (𝓝 (L x)))
    (hv : ∀ L : X →L[ℝ] ℝ, Tendsto (fun i => L (v i)) atTop (𝓝 (L y))) :
    ∀ L : X × X →L[ℝ] ℝ, Tendsto (fun i => L (u i,v i)) atTop (𝓝 (L (x,y))) := by
  intro L
  let f := L.comp (ContinuousLinearMap.inl ℝ X X)
  let g := L.comp (ContinuousLinearMap.inr ℝ X X)
  have e (x y : X) : L (x,y) = f x + g y := by
    change L (x,y) = L (x,0) + L (0,y)
    rw [← map_add]
    simp
  simp only [e]
  exact (hu f).add (hv g)

variable (P : ℝ → X →L[ℝ] X)
    (hP : ∀ R : ℝ, 0 ≤ R → ∃ K : ℝ, ∀ t : ℝ, |t| ≤ R → ‖P t‖ ≤ K)

include hP

private theorem orbitLocallyUniform {x : X} {u : ℕ → X} (h : Tendsto u atTop (𝓝 x)) :
    TendstoLocallyUniformlyOn (fun i t => P t (u i)) (fun t => P t x) atTop univ := by
  rw [Metric.tendstoLocallyUniformlyOn_iff]
  intro ε hε t _
  obtain ⟨K,hK⟩ := hP (|t|+1) (by positivity)
  have hn : Tendsto (fun i => K * ‖x-u i‖) atTop (𝓝 0) := by
    simpa only [sub_self,norm_zero,mul_zero] using
      ((tendsto_const_nhds (x := x)).sub h).norm.const_mul K
  refine ⟨Metric.ball t 1, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ zero_lt_one), ?_⟩
  filter_upwards [hn.eventually (gt_mem_nhds hε)] with i hi
  intro y hy
  have hyt : |y| ≤ |t| + 1 := by
    have d : |y-t| < 1 := by simpa only [Metric.mem_ball, Real.dist_eq] using hy
    calc
      |y| = |t+(y-t)| := by rw [add_sub_cancel]
      _ ≤ |t| + |y-t| := abs_add_le _ _
      _ ≤ _ := by linarith
  rw [dist_eq_norm, ← map_sub]
  exact (((P y).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (hK y hyt) (norm_nonneg _))).trans_lt hi

private theorem weakLimit_continuousOrbit {x : X} {u : ℕ → X}
    (hc : ∀ i, Continuous (fun t => P t (u i)))
    (h : ∀ L : X →L[ℝ] ℝ, Tendsto (fun i => L (u i)) atTop (𝓝 (L x))) :
    Continuous (fun t => P t x) := by
  let s := {a : X | Continuous (fun t => P t a)}
  refine weakLimit_mem_closedConvex (s := s) ?_ ?_ hc h
  · refine IsSeqClosed.isClosed fun v a hv ha => ?_
    exact continuousOn_univ.mp ((orbitLocallyUniform P hP ha).continuousOn
      (Eventually.frequently (Eventually.of_forall fun i => (show Continuous _ from hv i).continuousOn)))
  · intro y hy z hz a b _ _ _
    change Continuous (fun t => P t (a • y + b • z))
    simp only [map_add,map_smul]
    exact ((show Continuous (fun t => P t y) from hy).const_smul a).add
      ((show Continuous (fun t => P t z) from hz).const_smul b)

private theorem weakLimit_derivOrbit {x y : X} {u v : ℕ → X}
    (hd : ∀ i t, HasDerivAt (fun r => P r (u i)) (P t (v i)) t)
    (hu : ∀ L : X →L[ℝ] ℝ, Tendsto (fun i => L (u i)) atTop (𝓝 (L x)))
    (hv : ∀ L : X →L[ℝ] ℝ, Tendsto (fun i => L (v i)) atTop (𝓝 (L y))) :
    ∀ t, HasDerivAt (fun r => P r x) (P t y) t := by
  let s := {p : X × X | ∀ t, HasDerivAt (fun r => P r p.1) (P t p.2) t}
  refine weakLimit_mem_closedConvex (s := s) (u := fun i => (u i,v i)) (x := (x,y)) ?_ ?_ (fun i => hd i) (weakLimit_pair hu hv)
  · refine IsSeqClosed.isClosed fun w z hw hz => ?_
    intro t
    have fst : Tendsto (fun i => (w i).1) atTop (𝓝 z.1) := (continuous_fst.tendsto z).comp hz
    have snd : Tendsto (fun i => (w i).2) atTop (𝓝 z.2) := (continuous_snd.tendsto z).comp hz
    exact hasDerivAt_of_tendstoLocallyUniformlyOn (f := fun i r => P r (w i).1)
      isOpen_univ (orbitLocallyUniform P hP snd)
      (Eventually.of_forall fun i r _ => hw i r)
      (fun r _ => ((P r).continuous.tendsto _).comp fst) (mem_univ t)
  · intro y hy z hz a b _ _ _ t
    change HasDerivAt (fun r => P r (a • y.1 + b • z.1)) (P t (a • y.2 + b • z.2)) t
    simp only [map_add,map_smul]
    exact ((hy t).const_smul a).add ((hz t).const_smul b)

/-- Bounded orbit derivatives survive a weak limit. The only compactness input
is weak sequential compactness of bounded sets in the state space. -/
theorem contDiff_translationOrbit_of_weakLimit
    (hAdd : ∀ a b, P (a+b) = (P a).comp (P b)) (h0 : ∀ x, P 0 x = x)
    (hc : ∀ (v : ℕ → X) (C : ℝ), (∀ i, ‖v i‖ ≤ C) →
      ∃ y : X, ‖y‖ ≤ C ∧ ∃ k : ℕ → ℕ, StrictMono k ∧
        ∀ L : X →L[ℝ] ℝ, Tendsto (fun i => L (v (k i))) atTop (𝓝 (L y)))
    {B : ℝ} (n : ℕ) {u : ℕ → X} {x : X} (hx : ‖x‖ ≤ B)
    (h : ∀ L : X →L[ℝ] ℝ, Tendsto (fun i => L (u i)) atTop (𝓝 (L x)))
    (hs : ∀ i, ContDiff ℝ n (fun t => P t (u i)))
    (hb : ∀ i k, k ≤ n → ‖iteratedDeriv k (fun t => P t (u i)) 0‖ ≤ B) :
    ContDiff ℝ n (fun t => P t x) ∧ ∀ k ≤ n, ‖iteratedDeriv k (fun t => P t x) 0‖ ≤ B := by
  induction n generalizing u x with
  | zero =>
    refine ⟨contDiff_zero.mpr (weakLimit_continuousOrbit P hP (fun i => (hs i).continuous) h),?_⟩
    intro k hk
    simpa only [Nat.eq_zero_of_le_zero hk,iteratedDeriv_zero,h0] using hx
  | succ n ih =>
    let v (i : ℕ) := deriv (fun t => P t (u i)) 0
    have hv (i : ℕ) : ‖v i‖ ≤ B := by
      simpa only [v, iteratedDeriv_one] using hb i 1 (by omega)
    have hd (i : ℕ) (t : ℝ) : HasDerivAt (fun r => P r (u i)) (P t (v i)) t :=
      hasDerivAt_translationOrbit P hAdd (u i) (v i) (((hs i).differentiable
        (by simp) 0).hasDerivAt) t
    have he (i : ℕ) : deriv (fun r => P r (u i)) = fun r => P r (v i) :=
      funext fun r => (hd i r).deriv
    obtain ⟨y,hy,k,hk,hlim⟩ := hc v B hv
    have he' := weakLimit_derivOrbit P hP (u := u ∘ k) (v := v ∘ k)
      (fun i => hd (k i)) (fun L => (h L).comp hk.tendsto_atTop) hlim
    have de : deriv (fun r => P r x) = fun r => P r y := funext fun t => (he' t).deriv
    have hs' (i : ℕ) : ContDiff ℝ n (fun t => P t (v (k i))) := by
      rw [← he]
      exact (contDiff_succ_iff_deriv.mp (hs (k i))).2.2
    have hb' (i m : ℕ) (hm : m ≤ n) : ‖iteratedDeriv m (fun t => P t (v (k i))) 0‖ ≤ B := by
      rw [← he, ← iteratedDeriv_succ']
      exact hb (k i) _ (Nat.succ_le_succ hm)
    obtain ⟨hdy,hby⟩ := ih (u := v ∘ k) hy hlim hs' hb'
    constructor
    · rw [Nat.cast_succ]
      refine contDiff_succ_iff_deriv.mpr ⟨fun t => (he' t).differentiableAt,?_,?_⟩
      · simp
      · rw [de]
        exact hdy
    · rintro (_|m) hm
      · simpa only [iteratedDeriv_zero,h0] using hx
      · rw [iteratedDeriv_succ',de]
        exact hby m (Nat.le_of_succ_le_succ hm)

end DufetelleMath.Analysis
