/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.SmoothTimeScaledSeries
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! A smooth periodic function with prescribed time jets along a price
line, constructed by a convergent series of localized Taylor terms. -/

open Set Filter
open scoped ContDiff Topology

noncomputable section

namespace LSV

/-- Uniform derivative bounds on finitely many early terms complement
the summable bounds on the tail, so derivatives may be summed termwise. -/
theorem iteratedFDeriv_tsum_of_uniform_bounds_eventually
    (f : ℕ → ℝ × ℝ → ℝ) (hf : ∀ i, ContDiff ℝ ∞ (f i))
    (hB : ∀ i k, ∃ B, ∀ w, ‖iteratedFDeriv ℝ k (f i) w‖≤B)
    (ht : ∀ k : ℕ, ∀ᶠ i in atTop, ∀ x, ‖iteratedFDeriv ℝ k (f i) x‖≤(1/2:ℝ)^i)
    (k : ℕ) (x : ℝ × ℝ) :
    iteratedFDeriv ℝ k (fun w => ∑' i, f i w) x = ∑' i, iteratedFDeriv ℝ k (f i) x := by
  classical
  choose B hB using hB
  let v := fun k i => if ∀ x, ‖iteratedFDeriv ℝ k (f i) x‖≤(1/2:ℝ)^i then (1/2:ℝ)^i else B i k
  have sv (k : ℕ) : Summable (v k) := by
    refine (summable_geometric_of_lt_one (r := (1/2:ℝ)) (by norm_num) (by norm_num)).of_norm_bounded_eventually_nat ?_
    filter_upwards [ht k] with i hi
    rw [show v k i = (1/2:ℝ)^i from ite_eq_left hi, Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg (by norm_num : (0:ℝ)≤1/2) i)]
  refine iteratedFDeriv_tsum_apply hf (v := v) (fun n _ => sv n) (fun n i x _ => ?_) (by simp) x
  by_cases hh : ∀ x, ‖iteratedFDeriv ℝ n (f i) x‖≤(1/2:ℝ)^i
  · simpa only [v,ite_eq_left hh] using hh x
  · simpa only [v,ite_eq_right hh] using hB i n x

private def timeCutoff : ContDiffBump (0:ℝ) :=
  ⟨1,2,by norm_num,by norm_num⟩

private def boundaryTaylorTerm (g : ℕ → ℝ → ℝ) (n : ℕ) (w : ℝ × ℝ) : ℝ :=
  timeCutoff w.1*(w.1^n/(n.factorial:ℝ))*g n w.2

private theorem boundaryTaylorTerm_smooth (g : ℕ → ℝ → ℝ) (hg : ∀ n, ContDiff ℝ ∞ (g n)) (n : ℕ) :
    ContDiff ℝ ∞ (boundaryTaylorTerm g n) :=
  (((timeCutoff.contDiff.comp contDiff_fst).mul ((contDiff_fst.pow n).div_const _)).mul
    ((hg n).comp contDiff_snd))

private theorem boundaryTaylorTerm_time_support (g : ℕ → ℝ → ℝ) (n : ℕ) (w : ℝ × ℝ)
    (hw : 2 < |w.1|) : boundaryTaylorTerm g n w=0 := by
  have h : timeCutoff.rOut ≤ dist w.1 0 := by
    simpa only [timeCutoff,dist_zero_right,Real.norm_eq_abs] using hw.le
  simp only [boundaryTaylorTerm,timeCutoff.zero_of_le_dist h,zero_mul]

private theorem boundaryTaylorTerm_periodic {L : ℝ} (g : ℕ → ℝ → ℝ)
    (hg : ∀ n, Function.Periodic (g n) L) (n : ℕ) (t : ℝ) :
    Function.Periodic (fun x => boundaryTaylorTerm g n (t,x)) L := by
  intro x
  simp only [boundaryTaylorTerm,hg n x]

private theorem timeDilation_apply (r : ℝ) (w : ℝ × ℝ) :
    timeDilation r w=(r*w.1,w.2) := rfl

private theorem timeSlice_iteratedDeriv {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (k : ℕ) (t x : ℝ) :
    iteratedDeriv k (fun s => f (s,x)) t =
      iteratedFDeriv ℝ k f (t,x) (fun _ => (1,0)) := by
  let I := ContinuousLinearMap.inl ℝ ℝ ℝ
  let g := fun w : ℝ × ℝ => f (w+(0,x))
  have cg : ContDiff ℝ ∞ g :=
    hf.comp (contDiff_id.add contDiff_const)
  have he : (fun s => f (s,x))=g ∘ I := by
    funext s
    simp [g,I,ContinuousLinearMap.inl]
  rw [he,iteratedDeriv_eq_iteratedFDeriv,I.iteratedFDeriv_comp_right cg t (by simp)]
  change iteratedFDeriv ℝ k g (t,0) (fun _ => (1,0))=_
  rw [iteratedFDeriv_comp_add_right]
  simp

private theorem boundaryTaylorTerm_scaled_jet (g : ℕ → ℝ → ℝ) {δ : ℝ} (hδ : 0<δ)
    (n k : ℕ) (x : ℝ) :
    iteratedDeriv k (fun t => δ^n*boundaryTaylorTerm g n (timeDilation δ⁻¹ (t,x))) 0 =
      if k=n then g n x else 0 := by
  have hN : Metric.ball (0:ℝ) δ ∈ 𝓝 (0:ℝ) := Metric.ball_mem_nhds _ hδ
  have E : (fun t => δ^n*boundaryTaylorTerm g n (timeDilation δ⁻¹ (t,x))) =ᶠ[𝓝 (0:ℝ)]
      fun t => (g n x/(n.factorial:ℝ))*t^n := by
    filter_upwards [hN] with t ht
    have H : δ⁻¹*t ∈ Metric.closedBall (0:ℝ) timeCutoff.rIn := by
      rw [Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs,abs_mul,abs_inv,abs_of_pos hδ]
      change _ ≤ (1:ℝ)
      have hd : |t|<δ := by simpa [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs] using ht
      rw [inv_mul_eq_div]
      exact (div_le_one₀ hδ).2 hd.le
    rw [timeDilation_apply,boundaryTaylorTerm,timeCutoff.one_of_mem_closedBall H,one_mul]
    change δ^n*((δ⁻¹*t)^n/(n.factorial:ℝ)*g n x) = _
    rw [mul_pow, ← mul_assoc, ← mul_div_assoc, ← mul_assoc]
    rw [← mul_pow δ δ⁻¹, mul_inv_cancel₀ hδ.ne', one_pow, one_mul]
    ring
  rw [E.iteratedDeriv_eq k,iteratedDeriv_const_mul_field,iteratedDeriv_fun_pow_zero]
  split_ifs with h
  · have hn : (n.factorial:ℝ)≠0 := by exact_mod_cast Nat.factorial_ne_zero n
    field_simp
  · simp

/-- Arbitrary smooth periodic price profiles are realized as the
successive time derivatives on the initial line of a single smooth
periodic function. -/
theorem exists_smooth_periodic_prescribed_time_jets {L : ℝ} (hL : 0 < L)
    (g : ℕ → ℝ → ℝ) (hg : ∀ n, ContDiff ℝ ∞ (g n)) (hp : ∀ n, Function.Periodic (g n) L) :
    ∃ G : ℝ × ℝ → ℝ, ContDiff ℝ ∞ G ∧ (∀ t, Function.Periodic (fun x => G (t,x)) L) ∧
      ∀ k x, iteratedDeriv k (fun t => G (t,x)) 0=g k x := by
  let f := boundaryTaylorTerm g
  have hf (n : ℕ) : ContDiff ℝ ∞ (f n) := boundaryTaylorTerm_smooth g hg n
  have hB (n k : ℕ) : ∃ B : ℝ, 0≤B ∧ ∀ w, ‖iteratedFDeriv ℝ k (f n) w‖≤B :=
    norm_iteratedFDeriv_le_of_time_support_periodic (hf n) hL (boundaryTaylorTerm_time_support g n)
      (boundaryTaylorTerm_periodic g hp n) k
  choose B hB₀ hB using hB
  obtain ⟨δ,hδ,hs,hTail⟩ := exists_smooth_time_scaled_series f B hf hB₀ hB
  let F := fun n (w : ℝ × ℝ) => (δ n)^n*f n (timeDilation (δ n)⁻¹ w)
  let G := fun w => ∑' n, F n w
  have cF (n : ℕ) : ContDiff ℝ ∞ (F n) :=
    contDiff_const.mul ((hf n).comp (timeDilation _).contDiff)
  have pF (n : ℕ) (t : ℝ) : Function.Periodic (fun x => F n (t,x)) L := by
    intro x
    change δ n^n * f n ((δ n)⁻¹*t,x+L) = δ n^n * f n ((δ n)⁻¹*t,x)
    exact congrArg (δ n^n * ·) (boundaryTaylorTerm_periodic g hp n ((δ n)⁻¹*t) x)
  have cG : ContDiff ℝ ∞ G := hs
  refine ⟨G,cG,?_,?_⟩
  · intro t x
    exact tsum_congr fun n => pF n t x
  · intro k x
    have BB (i n : ℕ) : ∃ B, ∀ w, ‖iteratedFDeriv ℝ n (F i) w‖≤B := by
      obtain ⟨B,_,hB⟩ := norm_iteratedFDeriv_le_of_time_support_periodic (cF i) hL (R := 2)
        (fun w hw => by
          unfold F f
          rw [timeDilation_apply,boundaryTaylorTerm_time_support g i]
          · simp
          · change 2 < |(δ i)⁻¹ * w.1|
            rw [abs_mul,abs_inv,abs_of_nonneg (hδ i).1.le]
            have H : 1≤(δ i)⁻¹ := (one_le_inv₀ (hδ i).1).2 (hδ i).2
            exact hw.trans_le (le_mul_of_one_le_left (abs_nonneg _) H))
        (pF i) n
      exact ⟨B,hB⟩
    rw [timeSlice_iteratedDeriv cG k 0 x]
    change iteratedFDeriv ℝ k (fun w => ∑' i, F i w) (0,x) (fun _ => (1,0)) = _
    rw [iteratedFDeriv_tsum_of_uniform_bounds_eventually F cF BB hTail]
    let ev := ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => ℝ × ℝ) ℝ (fun _ => (1,0))
    have sm : Summable (fun n => iteratedFDeriv ℝ k (F n) (0,x)) := by
      refine (summable_geometric_of_lt_one (r := (1/2:ℝ)) (by norm_num) (by norm_num)).of_norm_bounded_eventually_nat ?_
      exact (hTail k).mono (fun n hn => hn (0,x))
    change ev (∑' n, iteratedFDeriv ℝ k (F n) (0,x))=_
    rw [ev.map_tsum sm]
    have eq (n : ℕ) : ev (iteratedFDeriv ℝ k (F n) (0,x))=if k=n then g n x else 0 := by
      change iteratedFDeriv ℝ k (F n) (0,x) (fun _ => (1,0))=_
      rw [← timeSlice_iteratedDeriv (cF n)]
      exact boundaryTaylorTerm_scaled_jet g (hδ n).1 n k x
    simp_rw [eq]
    rw [tsum_eq_single k (fun n hn => ite_eq_right (Ne.symm hn)),ite_eq_left rfl]

end LSV
