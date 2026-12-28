/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.AnalyticSquareIncrement
import Foundations.Analysis.PreconditionedResidualRadii

/-! An analytic local branch with a normed parameter and a Banach state. -/

open Filter Metric
open scoped NNReal Topology ContDiff

set_option autoImplicit false
set_option Elab.async false

namespace DufetelleMath.Analysis

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

local notation "P" => (E × X)
local notation "J" => ContinuousLinearMap.inr ℝ E X
local notation "I" => ContinuousLinearMap.id ℝ X

private theorem branchBlock_invertible (A : P →L[ℝ] X) (hA : ‖I - A ∘L J‖ ≤ 1/2) :
    ((ContinuousLinearMap.fst ℝ E X).prod A).IsInvertible := by
  let B := A ∘L J
  let K := ContinuousLinearMap.fst ℝ E X
  let R := ContinuousLinearMap.snd ℝ E X
  let L := A ∘L ContinuousLinearMap.inl ℝ E X
  have hb : B.IsInvertible :=
    (isInvertible_and_norm_inverse_le_of_preconditioned_half B
      (ContinuousLinearEquiv.refl ℝ X) le_rfl hA).1
  have h (e : E) (x : X) : A (e,x) = L e + B x := by
    change A (e,x) = A (e,0) + A (0,x)
    rw [← map_add]
    simp
  refine ContinuousLinearMap.IsInvertible.of_inverse
    (g := K.prod (B.inverse ∘L (R - L ∘L K))) ?_ ?_
  · apply ContinuousLinearMap.ext
    rintro ⟨e,x⟩
    refine Prod.ext rfl ?_
    change A (e,B.inverse (x - L e)) = x
    rw [h,hb.self_apply_inverse,add_sub_cancel]
  · apply ContinuousLinearMap.ext
    rintro ⟨e,x⟩
    refine Prod.ext rfl ?_
    change B.inverse (A (e,x) - L e) = x
    rw [hb.inverse_apply_eq,h,add_sub_cancel_left]

private theorem branchState_radius (F : P → X) (hf : AnalyticAt ℝ F 0)
    (hder : ‖I - fderiv ℝ F 0 ∘L J‖ ≤ 1/2) :
    ∃ r : ℝ, 0 < r ∧ ∀ p ∈ closedBall (0 : P) r,
      HasFDerivAt F (fderiv ℝ F p) p ∧ ‖I - fderiv ℝ F p ∘L J‖ ≤ 3/4 := by
  have hc : ContDiffAt ℝ 1 F 0 := hf.contDiffAt
  have hd : ContinuousAt (fderiv ℝ F) 0 := hc.continuousAt_fderiv (by simp)
  have hs : ContinuousAt (fun p => ‖I - fderiv ℝ F p ∘L J‖) 0 :=
    (continuousAt_const.sub (hd.clm_comp continuousAt_const)).norm
  have he : ∀ᶠ p in 𝓝 (0 : P), ‖I - fderiv ℝ F p ∘L J‖ < 3/4 :=
    hs.tendsto.eventually (gt_mem_nhds (hder.trans_lt (by norm_num : (1:ℝ)/2 < 3/4)))
  obtain ⟨r,hr,h⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((hc.eventually (by simp)).and he)
  exact ⟨r,hr,fun p hp =>
    ⟨((h hp).1.differentiableAt (by simp)).hasFDerivAt,(h hp).2.le⟩⟩

private theorem branchState_exists (F : P → X) (hf : AnalyticAt ℝ F 0)
    (hz : F 0 = 0) (hder : ‖I - fderiv ℝ F 0 ∘L J‖ ≤ 1/2) :
    ∃ u : P → X, Tendsto u (𝓝 0) (𝓝 0) ∧ u 0 = 0 ∧
      (∀ᶠ p in 𝓝 (0 : P), F (p.1,u p) = p.2) ∧
      ∀ᶠ p in 𝓝 (0 : P), F p = 0 → p.2 = u (p.1,0) := by
  classical
  obtain ⟨r,hr,hs⟩ := branchState_radius F hf hder
  let G (p : P) := F (p.1,0) - p.2
  have hp₀ : Tendsto (fun p : P => (p.1,(0 : X))) (𝓝 0) (𝓝 0) :=
    continuousAt_fst.prodMk continuousAt_const
  have hG : Tendsto G (𝓝 0) (𝓝 0) := by
    have h := (hf.continuousAt.tendsto.comp hp₀).sub
      (continuousAt_snd (p := (0 : P))).tendsto
    simpa only [G,Function.comp_def,hz,Prod.snd_zero,sub_zero] using h
  let good (p : P) := p.1 ∈ closedBall (0 : E) r ∧ ‖G p‖ ≤ r/4
  have hgood : ∀ᶠ p in 𝓝 (0 : P), good p := by
    have hu : ∀ᶠ e in 𝓝 (0 : E), e ∈ closedBall (0 : E) r := closedBall_mem_nhds _ hr
    have hv : ∀ᶠ x in 𝓝 (0 : X), x ∈ closedBall (0 : X) (r/4) :=
      closedBall_mem_nhds _ (by positivity)
    exact (continuousAt_fst.tendsto.eventually hu).and
      ((hG.eventually hv).mono fun _ hx => mem_closedBall_zero_iff.mp hx)
  have root (p : P) (hp : good p) :
      ∃ x : X, F (p.1,x) = p.2 ∧ ∀ y ∈ closedBall (0 : X) r,
        ‖y-x‖ ≤ 4 * ‖F (p.1,y) - p.2‖ := by
    have hin (x : X) (hx : x ∈ closedBall (0 : X) r) :
        (p.1,x) ∈ closedBall (0 : P) r :=
      mem_closedBall_zero_iff.mpr (max_le (mem_closedBall_zero_iff.mp hp.1)
        (mem_closedBall_zero_iff.mp hx))
    let d (x : X) := fderiv ℝ F (p.1,x) ∘L J
    have hd (x : X) (hx : x ∈ closedBall (0 : X) r) :
        HasFDerivAt (fun y => F (p.1,y) - p.2) (d x) x := by
      have ha : HasFDerivAt (fun y => (p.1,y)) J x :=
        (hasFDerivAt_const (𝕜 := ℝ) p.1 x).prodMk (hasFDerivAt_id x)
      exact ((hs _ (hin x hx)).1.comp x ha).sub_const p.2
    have hm : ‖G p‖ ≤ (1 - ((3/4 : ℝ≥0) : ℝ))*r := by
      refine hp.2.trans_eq ?_
      push_cast
      ring
    obtain ⟨x,_,he,hb⟩ := exists_zero_of_preconditioned_residual
      (fun x => F (p.1,x) - p.2) d (ContinuousLinearEquiv.refl ℝ X) 0 hr.le
      (q := (3/4 : ℝ≥0)) (by norm_num) (fun x hx => (hd x hx).hasFDerivWithinAt)
      (fun x hx => by push_cast; exact (hs _ (hin x hx)).2) hm
    refine ⟨x,sub_eq_zero.mp he,fun y hy => (hb y hy).trans_eq ?_⟩
    change ‖F (p.1,y) - p.2‖ / (1 - ((3/4 : ℝ≥0) : ℝ)) = _
    push_cast
    ring
  let u (p : P) := if hp : good p then (root p hp).choose else 0
  have hu : ∀ᶠ p in 𝓝 (0 : P), F (p.1,u p) = p.2 ∧ ∀ y ∈ closedBall (0 : X) r,
      ‖y-u p‖ ≤ 4 * ‖F (p.1,y) - p.2‖ := by
    filter_upwards [hgood] with p hp
    simpa only [u,dite_eq_left hp] using (root p hp).choose_spec
  have he : ∀ᶠ p in 𝓝 (0 : P), F p = 0 → p.2 = u (p.1,0) := by
    have hv : ∀ᶠ x in 𝓝 (0 : X), x ∈ closedBall (0 : X) r := closedBall_mem_nhds _ hr
    filter_upwards [hp₀.eventually hu,continuousAt_snd.tendsto.eventually hv] with p h₁ h₂ h₃
    have hl : ‖p.2-u (p.1,0)‖ ≤ 4 * ‖F p - 0‖ := h₁.2 p.2 h₂
    rw [h₃,sub_zero,norm_zero,mul_zero] at hl
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hl (norm_nonneg _)))
  refine ⟨u,?_,(he.self_of_nhds hz).symm,hu.mono fun _ h => h.1,he⟩
  have hb : ∀ᶠ p in 𝓝 (0 : P), ‖u p‖ ≤ 4 * ‖G p‖ := by
    filter_upwards [hu] with p hp
    simpa only [zero_sub,norm_neg] using hp.2 0 (mem_closedBall_self hr.le)
  exact squeeze_zero_norm' hb (by simpa only [norm_zero,mul_zero] using hG.norm.const_mul 4)

private theorem analyticIncomplete_zero (F : P → X) (hf : AnalyticAt ℝ F 0)
    (hz : F 0 = 0) (hder : ‖I - fderiv ℝ F 0 ∘L J‖ ≤ 1/2) :
    ∃ f : E → X, AnalyticAt ℝ f 0 ∧ f 0 = 0 ∧
      (∀ᶠ e in 𝓝 (0 : E), F (e,f e) = 0) ∧
      ∀ᶠ p in 𝓝 (0 : P), F p = 0 → p.2 = f p.1 := by
  obtain ⟨u,ht,h₀,hr,hu⟩ := branchState_exists F hf hz hder
  let G (p : P) := (p.1,F p)
  let g (p : P) := (p.1,u p)
  have hg : G 0 = 0 := Prod.ext rfl hz
  have ha : AnalyticAt ℝ G 0 := analyticAt_fst.prod hf
  obtain ⟨d,hd⟩ := branchBlock_invertible (fderiv ℝ F 0) hder
  have hD : HasStrictFDerivAt G (d : P →L[ℝ] P) 0 := by
    rw [hd]
    exact (ContinuousLinearMap.fst ℝ E X).hasStrictFDerivAt.prodMk hf.hasStrictFDerivAt
  have ht' : Tendsto g (𝓝 0) (𝓝 0) := continuousAt_fst.tendsto.prodMk_nhds ht
  have hr' : ∀ᶠ p in 𝓝 (0 : P), G (g p) = p := hr.mono fun _ h => Prod.ext rfl h
  have hi := analyticInverse_zero hg ha hD ht' hr'
  let j := ContinuousLinearMap.inl ℝ E X
  have hj : Tendsto j (𝓝 0) (𝓝 0) := by simpa only [map_zero] using j.continuous.tendsto 0
  have han : AnalyticAt ℝ g (j 0) := by rw [map_zero]; exact hi
  refine ⟨fun e => u (e,0),?_,h₀,hj.eventually hr,hu⟩
  exact analyticAt_snd.comp (han.comp (j.analyticAt 0))

/-- The state space alone must be complete. Solve the forced state equation
on a fixed ball, invert the triangular analytic map there by power series, and
restrict its inverse to zero forcing. The nearby solution is unique. -/
theorem exists_analyticIncompleteBranch (F : P → X) (x₀ : X)
    (hf : AnalyticAt ℝ F (0,x₀)) (hz : F (0,x₀) = 0)
    (hder : ‖I - fderiv ℝ F (0,x₀) ∘L J‖ ≤ 1/2) :
    ∃ f : E → X, AnalyticAt ℝ f 0 ∧ f 0 = x₀ ∧
      (∀ᶠ e in 𝓝 (0 : E), F (e,f e) = 0) ∧
      ∀ᶠ p in 𝓝 ((0 : E),x₀), F p = 0 → p.2 = f p.1 := by
  let a : P := (0,x₀)
  let G (p : P) := F (p + a)
  have ha : AnalyticAt ℝ G 0 := by
    have hh : AnalyticAt ℝ F (0 + a) := by rw [zero_add]; exact hf
    exact hh.comp (f := fun p => p+a) (analyticAt_id.add analyticAt_const)
  have h₀ : G 0 = 0 := by unfold G; rw [zero_add]; exact hz
  have hd : fderiv ℝ G 0 = fderiv ℝ F (0,x₀) := by
    unfold G
    rw [fderiv_comp_add_right,zero_add]
  obtain ⟨g,hg,hg₀,hr,hu⟩ := analyticIncomplete_zero G ha h₀ (by rw [hd]; exact hder)
  refine ⟨fun e => g e + x₀,hg.add analyticAt_const,(congrArg (· + x₀) hg₀).trans (zero_add _),?_,?_⟩
  · filter_upwards [hr] with e he
    simpa only [G,a,Prod.mk_add_mk,add_zero] using he
  · have ht : Tendsto (fun p : P => p-a) (𝓝 a) (𝓝 0) := by
      simpa only [id_eq,sub_self] using (continuousAt_id (x := a)).tendsto.sub_const a
    filter_upwards [ht.eventually hu] with p hp h
    have hh := hp (show G (p-a) = 0 by unfold G; rw [sub_add_cancel]; exact h)
    simpa only [a,Prod.fst_sub,Prod.snd_sub,sub_zero] using sub_eq_iff_eq_add.mp hh

end DufetelleMath.Analysis
