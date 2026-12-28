/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.PreconditionedResidualRadii
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Analytic.Constructions

/-! A uniform analytic branch for an equation with a bounded quadratic term. -/

open Filter Metric
open scoped NNReal Topology

set_option autoImplicit false
set_option Elab.async false

namespace DufetelleMath.Analysis

variable {A X : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup X] [NormedSpace ℝ X]

private theorem branch_of_residual_ball [CompleteSpace A] [CompleteSpace X]
    (F : A × X → X) {d r : ℝ} (hr : 0 ≤ r)
    (hF : ∀ z, AnalyticAt ℝ F z)
    (hsmall : ∀ h ∈ closedBall (0 : A) d, ∀ x ∈ closedBall (0 : X) r,
      ‖ContinuousLinearMap.id ℝ X - fderiv ℝ F (h,x) ∘L ContinuousLinearMap.inr ℝ A X‖ ≤ 1/2)
    (hself : ∀ h ∈ closedBall (0 : A) d, ∀ x ∈ closedBall (0 : X) r,
      x - F (h,x) ∈ closedBall (0 : X) r) :
    ∃ u : A → X, AnalyticOnNhd ℝ u (ball 0 d) ∧ ∀ h ∈ closedBall (0 : A) d,
      u h ∈ closedBall (0 : X) r ∧ F (h,u h) = 0 ∧
        ∀ x ∈ closedBall (0 : X) r, F (h,x) = 0 → x = u h := by
  classical
  let I := ContinuousLinearEquiv.refl ℝ X
  let J := ContinuousLinearMap.inr ℝ A X
  let D (h : A) (x : X) := fderiv ℝ F (h,x) ∘L J
  have hd (h : A) (x : X) : HasFDerivAt (fun y => F (h,y)) (D h x) x := by
    have hs : HasFDerivAt (fun y => (h,y)) J x :=
      (hasFDerivAt_const (𝕜 := ℝ) h x).prodMk (hasFDerivAt_id x)
    exact (hF (h,x)).differentiableAt.hasFDerivAt.comp x hs
  have root (h : A) (hh : h ∈ closedBall (0 : A) d) :
      ∃ u ∈ closedBall (0 : X) r, F (h,u) = 0 ∧
        (∀ x ∈ closedBall (0 : X) r, F (h,x) = 0 → x = u) ∧
        ∀ x ∈ closedBall (0 : X) r, ‖x-u‖ ≤ 2*‖F (h,x)‖ := by
    obtain ⟨u,hu,he,huniq,herr⟩ := exists_unique_zero_of_preconditioned_ball
      (fun x => F (h,x)) (D h) I 0 hr (q := (1/2 : ℝ≥0)) (by norm_num)
      (fun x _ => (hd h x).hasFDerivWithinAt)
      (fun x hx => by push_cast; exact hsmall h hh x hx)
      (hself h hh)
    refine ⟨u,hu,he,huniq,fun x hx => (herr x hx).trans_eq ?_⟩
    change ‖F (h,x)‖ / (1 - ((1/2 : ℝ≥0) : ℝ)) = _
    push_cast
    ring
  let u (h : A) := if hh : h ∈ closedBall (0 : A) d then (root h hh).choose else 0
  have hu (h : A) (hh : h ∈ closedBall (0 : A) d) :
      u h ∈ closedBall (0 : X) r ∧ F (h,u h) = 0 ∧
      (∀ x ∈ closedBall (0 : X) r, F (h,x) = 0 → x = u h) ∧
      ∀ x ∈ closedBall (0 : X) r, ‖x-u h‖ ≤ 2*‖F (h,x)‖ := by
    simpa only [u,dite_eq_left hh] using (root h hh).choose_spec
  refine ⟨u,?_,fun h hh => ⟨(hu h hh).1,(hu h hh).2.1,(hu h hh).2.2.1⟩⟩
  intro h hh
  have hc := ball_subset_closedBall hh
  have hx := (hu h hc).1
  have hnear : ∀ᶠ h' in 𝓝 h, h' ∈ closedBall (0 : A) d :=
    Filter.mem_of_superset (isOpen_ball.mem_nhds hh) ball_subset_closedBall
  have he : ∀ᶠ h' in 𝓝 h, F (h',u h') = 0 := hnear.mono fun h' hh' => (hu h' hh').2.1
  have herr : ∀ᶠ h' in 𝓝 h, ‖u h-u h'‖ ≤ 2*‖I (F (h',u h))‖ :=
    hnear.mono fun h' hh' => (hu h' hh').2.2.2 _ hx
  exact (analyticAt_and_norm_fderiv_preconditioned_branch (F := F) (u := u) I
    (hF (h,u h)) he herr le_rfl (hsmall h hc _ hx) le_rfl).1

private theorem quadratic_residual_state_bound (L : A →L[ℝ] X)
    (B : (A × X) →L[ℝ] (A × X) →L[ℝ] X) (f : X) (z : A × X)
    (hB : ‖B‖*‖z‖ ≤ 1/8) :
    let F (w : A × X) := w.2 - (f + L w.1 + B w w)
    ‖ContinuousLinearMap.id ℝ X - fderiv ℝ F z ∘L ContinuousLinearMap.inr ℝ A X‖ ≤ 1/2 := by
  intro F
  let J := ContinuousLinearMap.inr ℝ A X
  let U := ContinuousLinearMap.snd ℝ A X
  let V := L.comp (ContinuousLinearMap.fst ℝ A X)
  let Q := B z + B.flip z
  have hQ : HasFDerivAt (fun w => B w w) Q z := by
    simpa only [ContinuousLinearMap.comp_id,id_eq] using B.hasFDerivAt.clm_apply (hasFDerivAt_id z)
  have hd : HasFDerivAt F (U - (V + Q)) z :=
    U.hasFDerivAt.sub ((V.hasFDerivAt.const_add f).add hQ)
  have he : ContinuousLinearMap.id ℝ X - (U - (V + Q)).comp J = Q.comp J := by
    ext x
    change x - (x - (L 0 + Q (J x))) = Q (J x)
    rw [map_zero,zero_add,sub_sub_cancel]
  have hb : ‖Q‖ ≤ 1/2 := by
    have h₁ := (B.le_opNorm z).trans hB
    have h₂ : ‖B.flip z‖ ≤ 1/8 := (B.flip.le_opNorm z).trans (by rwa [B.opNorm_flip])
    exact (norm_add_le _ _).trans ((add_le_add h₁ h₂).trans (by norm_num))
  rw [hd.fderiv,he]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  exact (mul_le_of_le_one_right (norm_nonneg Q) (ContinuousLinearMap.norm_inr_le_one _ _ _)).trans hb

/-- A fixed radius and a data radius work for every linear and bilinear pair
with the given operator bounds. The state is unique on the entire closed ball
and depends analytically on the datum throughout the open data ball. -/
theorem exists_analytic_uniform_quadratic_branch [CompleteSpace A] [CompleteSpace X]
    (L : A →L[ℝ] X) (B : (A × X) →L[ℝ] (A × X) →L[ℝ] X)
    {K M r d : ℝ} (hL : ‖L‖ ≤ K) (hB : ‖B‖ ≤ M)
    (hr : 0 < r) (hMr : M*r ≤ 1/8) (hd : 0 < d) (hdr : d ≤ r) (hKd : K*d ≤ r/4)
    (f : X) (hf : ‖f‖ ≤ r/4) :
    ∃ u : A → X, AnalyticOnNhd ℝ u (ball 0 d) ∧ ∀ h ∈ closedBall (0 : A) d,
      u h ∈ closedBall (0 : X) r ∧ u h = f + L h + B (h,u h) (h,u h) ∧
        ∀ x ∈ closedBall (0 : X) r, x = f + L h + B (h,x) (h,x) → x = u h := by
  let F (z : A × X) := z.2 - (f + L z.1 + B z z)
  have hF (z : A × X) : AnalyticAt ℝ F z := by
    have hv := (L.comp (ContinuousLinearMap.fst ℝ A X)).analyticAt z
    have hq : AnalyticAt ℝ (fun w => B w w) z :=
      (B.analyticAt_bilinear (z,z)).comp₂ analyticAt_id analyticAt_id
    exact ((ContinuousLinearMap.snd ℝ A X).analyticAt z).sub
      ((analyticAt_const.add hv).add hq)
  have hz (h : A) (hh : h ∈ closedBall (0 : A) d) (x : X) (hx : x ∈ closedBall (0 : X) r) :
      ‖(h,x)‖ ≤ r :=
    max_le ((mem_closedBall_zero_iff.mp hh).trans hdr) (mem_closedBall_zero_iff.mp hx)
  have hm (z : A × X) (h : ‖z‖ ≤ r) : ‖B‖*‖z‖ ≤ 1/8 :=
    (mul_le_mul_of_nonneg_left h (norm_nonneg B)).trans
      ((mul_le_mul_of_nonneg_right hB hr.le).trans hMr)
  have hself (h : A) (hh : h ∈ closedBall (0 : A) d) (x : X) (hx : x ∈ closedBall (0 : X) r) :
      x - F (h,x) ∈ closedBall (0 : X) r := by
    change x - (x - (f + L h + B (h,x) (h,x))) ∈ _
    rw [sub_sub_cancel,mem_closedBall_zero_iff]
    have hL' := (L.le_opNorm h).trans ((mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hh)
      (norm_nonneg L)).trans ((mul_le_mul_of_nonneg_right hL hd.le).trans hKd))
    have hz' := hz h hh x hx
    have hB' := (B.le_opNorm₂ (h,x) (h,x)).trans
      (mul_le_mul (hm _ hz') hz' (norm_nonneg _) (by norm_num))
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hf hL')) hB' |>.trans ?_)
    linarith only [hr]
  obtain ⟨u,ha,hu⟩ := branch_of_residual_ball F hr.le hF
    (fun h hh x hx => quadratic_residual_state_bound L B f (h,x) (hm _ (hz h hh x hx)))
    hself
  refine ⟨u,ha,?_⟩
  intro h hh
  obtain ⟨hx,he,huniq⟩ := hu h hh
  exact ⟨hx,sub_eq_zero.mp he,fun x hx he => huniq x hx (sub_eq_zero.mpr he)⟩

end DufetelleMath.Analysis
