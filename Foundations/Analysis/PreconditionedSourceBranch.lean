/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.PreconditionedResidualRadii
import Mathlib.Analysis.Normed.Lp.ProdLp

/-! Applying the residual radii to a nonlinear source on the sum-norm product. -/

open Metric Set Filter
open scoped Topology ContDiff

namespace DufetelleMath.Analysis

variable {X D Y : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

private abbrev SumDomain (X D : Type*) := WithLp 1 (X × D)

/-- The state inclusion in the sum-norm parameter space. -/
noncomputable def sumStateInclusion : X →L[ℝ] SumDomain X D :=
  (WithLp.prodContinuousLinearEquiv 1 ℝ X D).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inl ℝ X D)

omit [CompleteSpace X] in
@[simp] theorem sumStateInclusion_apply (x : X) :
    sumStateInclusion (D := D) x = WithLp.toLp 1 (x, (0 : D)) := rfl

omit [CompleteSpace X] in
theorem norm_sumStateInclusion_le_one : ‖sumStateInclusion (X := X) (D := D)‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [sumStateInclusion_apply, WithLp.prod_norm_eq_of_L1]
  simp

/-- The state residual with the reference source subtracted at zero. -/
noncomputable def centeredSourceResidual
    (rate : X →L[ℝ] Y) (N : SumDomain X D → Y) (x : X) (e : D) : Y :=
  rate x + N 0 - N (WithLp.toLp 1 (x,e))

/-- The state derivative of the centered source residual. -/
noncomputable def centeredSourceResidualStateDerivative
    (rate : X →L[ℝ] Y) (N : SumDomain X D → Y) (x : X) (e : D) : X →L[ℝ] Y :=
  rate - (fderiv ℝ N (WithLp.toLp 1 (x,e))).comp sumStateInclusion

omit [CompleteSpace X] [CompleteSpace Y] in
/-- Centering the source by its reference value does not change the state derivative. -/
theorem centeredSourceResidualStateDerivative_zero_eq_fderiv
    (rate : X →L[ℝ] Y) (N : SumDomain X D → Y) (hN : DifferentiableAt ℝ N 0) :
    centeredSourceResidualStateDerivative rate N 0 0 =
      fderiv ℝ (fun x => rate x - N (WithLp.toLp 1 (x,(0 : D)))) 0 := by
  let I : X →L[ℝ] SumDomain X D := sumStateInclusion
  have hn : HasFDerivAt N (fderiv ℝ N 0) (I 0) := by
    rw [map_zero]
    exact hN.hasFDerivAt
  have hh := (rate.hasFDerivAt.sub (hn.comp 0 I.hasFDerivAt)).fderiv
  exact hh.symm

omit [NormedSpace ℝ X] [CompleteSpace X] [NormedSpace ℝ D] in
private theorem withLp_pair_mem_closedBall {r : ℝ} {x : X} {e : D} (h : ‖x‖ + ‖e‖ ≤ r) :
    WithLp.toLp 1 (x,e) ∈ closedBall (0 : SumDomain X D) r := by
  rwa [mem_closedBall, dist_zero_right, WithLp.prod_norm_eq_of_L1]

omit [CompleteSpace X] in
private theorem norm_centeredSourceResidualStateDerivative_sub_le
    (rate : X →L[ℝ] Y) (N : SumDomain X D → Y) {R H₂ : ℝ} (hR : 0 < R)
    (hN : AnalyticOnNhd ℝ N (ball 0 R))
    (h₂ : ∀ z, ‖z‖ ≤ R/2 → ‖iteratedFDeriv ℝ 2 N z‖ ≤ H₂)
    (x : X) (e : D) (hs : ‖x‖+‖e‖ ≤ R/2) :
    ‖centeredSourceResidualStateDerivative rate N x e - centeredSourceResidualStateDerivative rate N 0 0‖ ≤
      H₂*(‖x‖+‖e‖) := by
  let S := closedBall (0 : SumDomain X D) (R/2)
  let z := WithLp.toLp 1 (x,e)
  let I : X →L[ℝ] SumDomain X D := sumStateInclusion
  have hS0 : (0 : SumDomain X D) ∈ S := mem_closedBall_self (by positivity)
  have hz : z ∈ S := withLp_pair_mem_closedBall hs
  have hdiff (w : SumDomain X D) (hw : w ∈ S) : DifferentiableAt ℝ (fderiv ℝ N) w :=
    (hN w (mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hw).trans_lt (by linarith)))).fderiv.differentiableAt
  have hn (w : SumDomain X D) (hw : w ∈ S) : ‖fderiv ℝ (fderiv ℝ N) w‖ ≤ H₂ := by
    have he := norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (f := N) (x := w) (n := 1)
    rw [norm_iteratedFDeriv_one] at he
    exact he.trans_le (h₂ w (mem_closedBall_zero_iff.mp hw))
  have hlip : ‖fderiv ℝ N z - fderiv ℝ N 0‖ ≤ H₂ * ‖z‖ := by
    simpa only [sub_zero] using Convex.norm_image_sub_le_of_norm_fderiv_le
      hdiff hn (convex_closedBall 0 _) hS0 hz
  have he : centeredSourceResidualStateDerivative rate N x e -
      centeredSourceResidualStateDerivative rate N 0 0 = (fderiv ℝ N 0 - fderiv ℝ N z).comp I := by
    change (rate - (fderiv ℝ N z).comp I) - (rate - (fderiv ℝ N 0).comp I) = _
    rw [ContinuousLinearMap.sub_comp]
    abel
  rw [he]
  calc
    _ ≤ ‖fderiv ℝ N 0 - fderiv ℝ N z‖ * ‖I‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖fderiv ℝ N z - fderiv ℝ N 0‖ := by
      rw [norm_sub_rev]
      exact mul_le_of_le_one_right (norm_nonneg _) norm_sumStateInclusion_le_one
    _ ≤ H₂ * (‖x‖+‖e‖) := by
      simpa only [z, WithLp.prod_norm_eq_of_L1, WithLp.toLp_fst, WithLp.toLp_snd, Prod.fst, Prod.snd] using hlip

omit [CompleteSpace X] in
private theorem centeredSourceResidual_contraction_data
    (rate : X →L[ℝ] Y) (N : SumDomain X D → Y)
    {R B H₁ H₂ : ℝ} (hR : 0 < R)
    (hN : AnalyticOnNhd ℝ N (ball 0 R))
    (h₁ : ∀ z, ‖z‖ ≤ R/2 → ‖fderiv ℝ N z‖ ≤ H₁)
    (h₂ : ∀ z, ‖z‖ ≤ R/2 → ‖iteratedFDeriv ℝ 2 N z‖ ≤ H₂)
    (hJ : (centeredSourceResidualStateDerivative rate N 0 0).IsInvertible)
    (hJnorm : ‖(centeredSourceResidualStateDerivative rate N 0 0).inverse‖ ≤ B) :
    let G := centeredSourceResidual rate N
    let A := centeredSourceResidualStateDerivative rate N
    ∃ L : Y ≃L[ℝ] X,
      (A 0 0).inverse = L.toContinuousLinearMap ∧ ‖L.toContinuousLinearMap‖ ≤ B ∧
      L.toContinuousLinearMap.comp (A 0 0) = ContinuousLinearMap.id ℝ X ∧
      (∀ x e, ‖x‖+‖e‖ ≤ R/2 → HasFDerivAt (fun y => G y e) (A x e) x) ∧
      (∀ x e, ‖x‖+‖e‖ ≤ R/2 → ‖A x e - A 0 0‖ ≤ H₂*(‖x‖+‖e‖)) ∧
      (∀ e, ‖e‖ ≤ R/2 → ‖G 0 e‖ ≤ H₁*‖e‖) := by
  intro G A
  let I : X →L[ℝ] SumDomain X D := sumStateInclusion
  let S := closedBall (0 : SumDomain X D) (R/2)
  have hc : Convex ℝ S := convex_closedBall 0 _
  have hS0 : (0 : SumDomain X D) ∈ S := mem_closedBall_self (by positivity)
  have ha (z : SumDomain X D) (hz : z ∈ S) : AnalyticAt ℝ N z :=
    hN z (mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hz).trans_lt (by linarith)))
  have hLip₁ (z : SumDomain X D) (hz : z ∈ S) : ‖N z - N 0‖ ≤ H₁ * ‖z‖ := by
    simpa only [sub_zero] using Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z hz => (ha z hz).differentiableAt)
      (fun z hz => h₁ z (mem_closedBall_zero_iff.mp hz)) hc hS0 hz
  have hD (x : X) (e : D) (h : ‖x‖+‖e‖ ≤ R/2) :
      HasFDerivAt (fun y => G y e) (A x e) x := by
    let j (y : X) := WithLp.toLp 1 (y,e)
    have hj : HasFDerivAt j I x := by
      have he : j = fun y => I y + WithLp.toLp 1 ((0 : X),e) := by
        funext y
        change WithLp.toLp 1 (y,e) = WithLp.toLp 1 (y,(0 : D)) + WithLp.toLp 1 ((0 : X),e)
        rw [← WithLp.toLp_add]
        simp
      rw [he]
      exact I.hasFDerivAt.add_const _
    exact (rate.hasFDerivAt.add_const (N 0)).sub
      (((ha (j x) (withLp_pair_mem_closedBall h)).differentiableAt.hasFDerivAt).comp x hj)
  have hcurv (x : X) (e : D) (h : ‖x‖+‖e‖ ≤ R/2) :
      ‖A x e - A 0 0‖ ≤ H₂ * (‖x‖+‖e‖) :=
    norm_centeredSourceResidualStateDerivative_sub_le rate N hR hN h₂ x e h
  have hres (e : D) (he : ‖e‖ ≤ R/2) : ‖G 0 e‖ ≤ H₁*‖e‖ := by
    change ‖rate 0 + N 0 - N (WithLp.toLp 1 ((0 : X),e))‖ ≤ _
    rw [map_zero, zero_add, norm_sub_rev]
    simpa only [WithLp.prod_norm_eq_of_L1, WithLp.toLp_fst, WithLp.toLp_snd, Prod.fst, Prod.snd, norm_zero, zero_add] using
      hLip₁ (WithLp.toLp 1 ((0 : X),e)) (withLp_pair_mem_closedBall (by simpa only [norm_zero, zero_add] using he))
  obtain ⟨J, hJ'⟩ := hJ
  let L := J.symm
  have hJa : J.toContinuousLinearMap = A 0 0 := hJ'
  have hInv : (A 0 0).inverse = L.toContinuousLinearMap := by
    rw [← hJa]; exact ContinuousLinearMap.inverse_equiv J
  have hL : ‖L.toContinuousLinearMap‖ ≤ B := hInv ▸ hJnorm
  have hl : L.toContinuousLinearMap.comp (A 0 0) = ContinuousLinearMap.id ℝ X := by
    rw [← hJa]
    exact ContinuousLinearMap.ext J.symm_apply_apply
  exact ⟨L,hInv,hL,hl,hD,hcurv,hres⟩

/-- The radii of equation (4) apply when the first two source derivatives have
the stated bounds in the combined state and data sum norm. -/
theorem exists_zero_of_centeredSourceResidual_radii
    (rate : X →L[ℝ] Y) (N : SumDomain X D → Y)
    {R B H₁ H₂ : ℝ} (hR : 0 < R) (hB : 0 < B) (hH₁ : 0 < H₁) (hH₂ : 0 < H₂)
    (hN : AnalyticOnNhd ℝ N (ball 0 R))
    (h₁ : ∀ z, ‖z‖ ≤ R/2 → ‖fderiv ℝ N z‖ ≤ H₁)
    (h₂ : ∀ z, ‖z‖ ≤ R/2 → ‖iteratedFDeriv ℝ 2 N z‖ ≤ H₂)
    (hJ : (centeredSourceResidualStateDerivative rate N 0 0).IsInvertible)
    (hJnorm : ‖(centeredSourceResidualStateDerivative rate N 0 0).inverse‖ ≤ B) :
    let r := min (R/4) ((4*B*H₂)⁻¹)
    let d := min r (r/(2*B*H₁))
    ∀ e : D, ‖e‖ ≤ d → ∃ x ∈ closedBall (0 : X) r,
      centeredSourceResidual rate N x e = 0 ∧
      (∀ y ∈ closedBall (0 : X) r, centeredSourceResidual rate N y e = 0 → y = x) ∧
      ∀ y ∈ closedBall (0 : X) r, ‖y-x‖ ≤
        2 * ‖(centeredSourceResidualStateDerivative rate N 0 0).inverse (centeredSourceResidual rate N y e)‖ := by
  obtain ⟨L,hInv,hL,hl,hD,hcurv,hres⟩ :=
    centeredSourceResidual_contraction_data rate N hR hN h₁ h₂ hJ hJnorm
  rw [hInv]
  exact exists_zero_of_preconditioned_radii (centeredSourceResidual rate N)
    (centeredSourceResidualStateDerivative rate N) L hR hB hH₁ hH₂ hL hl hD hcurv hres

/-- A fixed source perturbation can use half of the displacement budget
for the centered nonlinear source, with the same state radius. -/
theorem exists_zero_of_centeredSourceResidual_forced_radii
    (rate : X →L[ℝ] Y) (N : SumDomain X D → Y)
    {R B H₁ H₂ : ℝ} (hR : 0 < R) (hB : 0 < B) (hH₁ : 0 < H₁) (hH₂ : 0 < H₂)
    (hN : AnalyticOnNhd ℝ N (ball 0 R))
    (h₁ : ∀ z, ‖z‖ ≤ R/2 → ‖fderiv ℝ N z‖ ≤ H₁)
    (h₂ : ∀ z, ‖z‖ ≤ R/2 → ‖iteratedFDeriv ℝ 2 N z‖ ≤ H₂)
    (hJ : (centeredSourceResidualStateDerivative rate N 0 0).IsInvertible)
    (hJnorm : ‖(centeredSourceResidualStateDerivative rate N 0 0).inverse‖ ≤ B) :
    let r := min (R/4) ((4*B*H₂)⁻¹)
    let d := min r (r/(4*B*H₁))
    ∀ (e : D) (f : Y), ‖e‖ ≤ d → B * ‖f‖ ≤ r/4 → ∃ x ∈ closedBall (0 : X) r,
      centeredSourceResidual rate N x e = f ∧
      (∀ y ∈ closedBall (0 : X) r, centeredSourceResidual rate N y e = f → y = x) ∧
      ∀ y ∈ closedBall (0 : X) r, ‖y-x‖ ≤
        2 * ‖(centeredSourceResidualStateDerivative rate N 0 0).inverse
          (centeredSourceResidual rate N y e - f)‖ := by
  obtain ⟨L,hInv,hL,hl,hD,hcurv,hres⟩ :=
    centeredSourceResidual_contraction_data rate N hR hN h₁ h₂ hJ hJnorm
  rw [hInv]
  exact exists_zero_of_preconditioned_forced_radii (centeredSourceResidual rate N)
    (centeredSourceResidualStateDerivative rate N) L hR hB hH₁ hH₂ hL hl hD hcurv hres


/-- Exchange the two parameter coordinates and equip the resulting product with its sum norm. -/
noncomputable def dataStateToSum : D × X →L[ℝ] SumDomain X D :=
  (WithLp.prodContinuousLinearEquiv 1 ℝ X D).symm.toContinuousLinearMap.comp
    (ContinuousLinearEquiv.prodComm ℝ D X).toContinuousLinearMap

omit [CompleteSpace X] in
@[simp] theorem dataStateToSum_apply (z : D × X) :
    dataStateToSum z = WithLp.toLp 1 (z.2,z.1) := rfl

omit [CompleteSpace X] in
theorem norm_dataStateToSum (z : D × X) : ‖dataStateToSum z‖ = ‖z.1‖ + ‖z.2‖ := by
  rw [dataStateToSum_apply, WithLp.prod_norm_eq_of_L1]
  exact add_comm ‖z.2‖ ‖z.1‖

section Affine

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [CompleteSpace Y] in
private theorem iteratedFDeriv_affine_eq_zero
    (A : E →L[ℝ] Y) (c : Y) {j : ℕ} (hj : 2 ≤ j) (z : E) :
    iteratedFDeriv ℝ j (fun w => A w + c) z = 0 := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  have hn : n ≠ 0 := by omega
  have he : fderiv ℝ (fun w => A w + c) = fun _ => A := by
    funext w
    exact (A.hasFDerivAt.add_const c : HasFDerivAt (fun w => A w + c) A w).fderiv
  ext m
  rw [iteratedFDeriv_succ_apply_right, he, iteratedFDeriv_const_of_ne hn]
  rfl

end Affine

omit [CompleteSpace X] in
/-- The affine part of the residual contributes no derivative of order two
or higher. The remaining multiderivative is the negative source derivative. -/
theorem iteratedFDeriv_centeredSourceResidual_apply
    (rate : X →L[ℝ] Y) (N : SumDomain X D → Y)
    {R : ℝ} (hN : AnalyticOnNhd ℝ N (ball 0 R)) {j : ℕ} (hj : 2 ≤ j)
    (z : D × X) (hz : dataStateToSum z ∈ ball (0 : SumDomain X D) R)
    (m : Fin j → D × X) :
    iteratedFDeriv ℝ j (fun w : D × X => centeredSourceResidual rate N w.2 w.1) z m =
      -iteratedFDeriv ℝ j N (dataStateToSum z) (fun i => dataStateToSum (m i)) := by
  let L : D × X →L[ℝ] SumDomain X D := dataStateToSum
  let A : D × X →L[ℝ] Y := rate.comp (ContinuousLinearMap.snd ℝ D X)
  let f (z : D × X) := A z + N 0
  let g := N ∘ L
  let B : Set (SumDomain X D) := ball 0 R
  have hB : IsOpen B := isOpen_ball
  have hpre : IsOpen (L ⁻¹' B) := L.continuous.isOpen_preimage _ hB
  have hcd : ContDiffOn ℝ j N B := fun w hw => (hN w hw).contDiffAt.contDiffWithinAt
  have hfa : ContDiffAt ℝ j f z := A.contDiff.contDiffAt.add contDiffAt_const
  have hga : ContDiffAt ℝ j g z := ((hN (L z) hz).comp (L.analyticAt z)).contDiffAt
  have hg := L.iteratedFDerivWithin_comp_right hcd hB.uniqueDiffOn hpre.uniqueDiffOn hz le_rfl
  rw [iteratedFDerivWithin_of_isOpen j hpre hz, iteratedFDerivWithin_of_isOpen j hB hz] at hg
  have he : iteratedFDeriv ℝ j f z = 0 := iteratedFDeriv_affine_eq_zero A (N 0) hj z
  change iteratedFDeriv ℝ j (f-g) z m = _
  rw [iteratedFDeriv_sub_apply hfa hga, he, zero_sub, neg_apply, hg,
    ContinuousMultilinearMap.compContinuousLinearMap_apply]

omit [CompleteSpace X] in
/-- At every point of the source ball, all residual derivatives from the
second order onwards come from the source. Their directional bounds use
the sum of the two norms, including in the ordinary product coordinates. -/
theorem norm_iteratedFDeriv_centeredSourceResidual_apply_le
    (rate : X →L[ℝ] Y) (N : SumDomain X D → Y)
    {R M : ℝ} (hN : AnalyticOnNhd ℝ N (ball 0 R)) {j : ℕ} (hj : 2 ≤ j)
    (z : D × X) (hz : dataStateToSum z ∈ ball (0 : SumDomain X D) R)
    (hM : ‖iteratedFDeriv ℝ j N (dataStateToSum z)‖ ≤ M)
    (m : Fin j → D × X) :
    ‖iteratedFDeriv ℝ j (fun w : D × X => centeredSourceResidual rate N w.2 w.1) z m‖ ≤
      M * ∏ i, (‖(m i).1‖ + ‖(m i).2‖) := by
  rw [iteratedFDeriv_centeredSourceResidual_apply rate N hN hj z hz m, norm_neg]
  let L : D × X →L[ℝ] SumDomain X D := dataStateToSum
  have hb := (iteratedFDeriv ℝ j N (L z)).le_opNorm (fun i => L (m i))
  have hpos : 0 ≤ ∏ i : Fin j, ‖L (m i)‖ := Finset.prod_nonneg fun i _ => norm_nonneg (L (m i))
  refine hb.trans ?_
  simpa only [L, norm_dataStateToSum] using mul_le_mul_of_nonneg_right hM hpos


omit [CompleteSpace X] [CompleteSpace Y] in
private theorem hasFDerivAt_centeredSourceResidual_product
    (rate : X →L[ℝ] Y) (N : SumDomain X D → Y) (z : D × X)
    (hN : DifferentiableAt ℝ N (dataStateToSum z)) :
    HasFDerivAt (fun w : D × X => centeredSourceResidual rate N w.2 w.1)
      (rate.comp (ContinuousLinearMap.snd ℝ D X) -
        (fderiv ℝ N (dataStateToSum z)).comp dataStateToSum) z := by
  let L : D × X →L[ℝ] SumDomain X D := dataStateToSum
  let A : D × X →L[ℝ] Y := rate.comp (ContinuousLinearMap.snd ℝ D X)
  exact (A.hasFDerivAt.add_const (N 0)).sub (hN.hasFDerivAt.comp z L.hasFDerivAt)

omit [CompleteSpace X] [CompleteSpace Y] in
private theorem fderiv_centeredSourceResidual_comp_inr
    (rate : X →L[ℝ] Y) (N : SumDomain X D → Y) (z : D × X)
    (hN : DifferentiableAt ℝ N (dataStateToSum z)) :
    (fderiv ℝ (fun w : D × X => centeredSourceResidual rate N w.2 w.1) z).comp
      (ContinuousLinearMap.inr ℝ D X) = centeredSourceResidualStateDerivative rate N z.2 z.1 := by
  rw [(hasFDerivAt_centeredSourceResidual_product rate N z hN).fderiv]
  rfl

omit [CompleteSpace X] [CompleteSpace Y] in
private theorem norm_fderiv_centeredSourceResidual_comp_inl_le
    (rate : X →L[ℝ] Y) (N : SumDomain X D → Y) (z : D × X)
    (hN : DifferentiableAt ℝ N (dataStateToSum z))
    {H₁ : ℝ} (h₁ : ‖fderiv ℝ N (dataStateToSum z)‖ ≤ H₁) :
    ‖(fderiv ℝ (fun w : D × X => centeredSourceResidual rate N w.2 w.1) z).comp
      (ContinuousLinearMap.inl ℝ D X)‖ ≤ H₁ := by
  have H0 : 0 ≤ H₁ := (norm_nonneg _).trans h₁
  rw [(hasFDerivAt_centeredSourceResidual_product rate N z hN).fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ H0 fun e => ?_
  let L : D × X →L[ℝ] SumDomain X D := dataStateToSum
  let w : D × X := (e,(0 : X))
  change ‖rate 0 - fderiv ℝ N (L z) (L w)‖ ≤ _
  rw [map_zero, zero_sub, norm_neg]
  have hb := ((fderiv ℝ N (L z)).le_opNorm (L w)).trans
    (mul_le_mul_of_nonneg_right h₁ (norm_nonneg (L w)))
  simpa only [L, norm_dataStateToSum, w, Prod.fst, Prod.snd, norm_zero, add_zero] using hb

/-- The state and data radii, uniqueness, residual estimate and first
three derivative bounds of a centered source branch. -/
def HasAnalyticSourceBranch
    (rate : X →L[ℝ] Y) (N : SumDomain X D → Y) (R B H₁ H₂ H₃ : ℝ) : Prop :=
    let r := min (R/4) ((4*B*H₂)⁻¹)
    let d := min r (r/(2*B*H₁))
    let U₁ := 2*B*H₁
    let U₂ := 2*B*H₂*(1+U₁)^2
    let U₃ := 2*B*(H₃*(1+U₁)^3 + 3*H₂*(1+U₁)*U₂)
    ∃ u : D → X, u 0 = 0 ∧
      (∀ e ∈ closedBall 0 d, u e ∈ closedBall 0 r ∧ centeredSourceResidual rate N (u e) e = 0 ∧
        (∀ x ∈ closedBall 0 r, centeredSourceResidual rate N x e = 0 → x = u e) ∧
        ∀ x ∈ closedBall 0 r, ‖x-u e‖ ≤
          2 * ‖(centeredSourceResidualStateDerivative rate N 0 0).inverse
            (centeredSourceResidual rate N x e)‖) ∧
      AnalyticOnNhd ℝ u (ball 0 d) ∧ ∀ e ∈ ball 0 d,
        ‖fderiv ℝ u e‖ ≤ U₁ ∧ ‖iteratedFDeriv ℝ 2 u e‖ ≤ U₂ ∧ ‖iteratedFDeriv ℝ 3 u e‖ ≤ U₃

/-- On the interior data radius the centered residual has an analytic branch.
The first three Fréchet derivatives satisfy the bounds in equation (5). -/
theorem exists_analytic_centeredSourceResidual_branch [CompleteSpace D]
    (rate : X →L[ℝ] Y) (N : SumDomain X D → Y)
    {R B H₁ H₂ H₃ : ℝ} (hR : 0 < R) (hB : 0 < B) (hH₁ : 0 < H₁) (hH₂ : 0 < H₂)
    (hH₃ : 0 ≤ H₃)
    (hN : AnalyticOnNhd ℝ N (ball 0 R))
    (hfirst : ∀ z, ‖z‖ ≤ R/2 → ‖iteratedFDeriv ℝ 1 N z‖ ≤ H₁)
    (h₂ : ∀ z, ‖z‖ ≤ R/2 → ‖iteratedFDeriv ℝ 2 N z‖ ≤ H₂)
    (h₃ : ∀ z, ‖z‖ ≤ R/2 → ‖iteratedFDeriv ℝ 3 N z‖ ≤ H₃)
    (hJ : (centeredSourceResidualStateDerivative rate N 0 0).IsInvertible)
    (hJnorm : ‖(centeredSourceResidualStateDerivative rate N 0 0).inverse‖ ≤ B) :
    HasAnalyticSourceBranch rate N R B H₁ H₂ H₃ := by
  unfold HasAnalyticSourceBranch
  classical
  intro r d U₁ U₂ U₃
  have h₁ (z) (hz : ‖z‖ ≤ R/2) : ‖fderiv ℝ N z‖ ≤ H₁ := by
    simpa only [norm_iteratedFDeriv_one] using hfirst z hz
  let F (z : D × X) := centeredSourceResidual rate N z.2 z.1
  let A := centeredSourceResidualStateDerivative rate N
  let W : D × X →L[ℝ] SumDomain X D := dataStateToSum
  have hroot := exists_zero_of_centeredSourceResidual_radii rate N hR hB hH₁ hH₂ hN h₁ h₂ hJ hJnorm
  let u (e : D) := if he : e ∈ closedBall (0 : D) d
    then (hroot e (mem_closedBall_zero_iff.mp he)).choose else 0
  have solution (e : D) (he : e ∈ closedBall (0 : D) d) :
      u e ∈ closedBall (0 : X) r ∧ F (e,u e) = 0 ∧
        (∀ x ∈ closedBall (0 : X) r, F (e,x) = 0 → x = u e) ∧
        ∀ x ∈ closedBall (0 : X) r, ‖x-u e‖ ≤ 2 * ‖(A 0 0).inverse (F (e,x))‖ := by
    simpa only [u, dite_eq_left he, F, A] using (hroot e (mem_closedBall_zero_iff.mp he)).choose_spec
  have ⟨hr,hd,hhalf,hsmall,_⟩ := preconditioned_radii_bounds hR hB hH₁ hH₂
  have hzero : u 0 = 0 := by
    have hz : F (0,0) = 0 := by
      change rate 0 + N 0 - N 0 = 0
      simp
    exact ((solution 0 (mem_closedBall_self hd.le)).2.2.1 0 (mem_closedBall_self hr.le) hz).symm
  obtain ⟨J, hJ'⟩ := hJ
  let L := J.symm
  have hJa : J.toContinuousLinearMap = A 0 0 := hJ'
  have hInv : (A 0 0).inverse = L.toContinuousLinearMap := by
    rw [← hJa]; exact ContinuousLinearMap.inverse_equiv J
  have hL : ‖L.toContinuousLinearMap‖ ≤ B := hInv ▸ hJnorm
  have hl : L.toContinuousLinearMap.comp (A 0 0) = ContinuousLinearMap.id ℝ X := by
    rw [← hJa]
    exact ContinuousLinearMap.ext J.symm_apply_apply
  have branch (e : D) (he : e ∈ ball (0 : D) d) : AnalyticAt ℝ u e ∧
      (‖fderiv ℝ u e‖ ≤ U₁ ∧ ‖iteratedFDeriv ℝ 2 u e‖ ≤ U₂ ∧ ‖iteratedFDeriv ℝ 3 u e‖ ≤ U₃) := by
    have hclose := ball_subset_closedBall he
    have hstate := (solution e hclose).1
    have hs : ‖u e‖+‖e‖ ≤ r+d :=
      add_le_add (mem_closedBall_zero_iff.mp hstate) (mem_closedBall_zero_iff.mp hclose)
    have hinside : ‖W (e,u e)‖ ≤ R/2 := by
      rw [norm_dataStateToSum, add_comm]
      exact hs.trans hhalf
    have hb : W (e,u e) ∈ ball (0 : SumDomain X D) R :=
      mem_ball_zero_iff.mpr (hinside.trans_lt (by linarith))
    have hw := hN (W (e,u e)) hb
    have hF : AnalyticAt ℝ F (e,u e) := by
      have hlinear := ((rate.comp (ContinuousLinearMap.snd ℝ D X)).analyticAt (e,u e))
      exact (hlinear.add analyticAt_const).sub (hw.comp (W.analyticAt (e,u e)))
    have hnear : ∀ᶠ e' in 𝓝 e, e' ∈ ball (0 : D) d := isOpen_ball.mem_nhds he
    have hsol : ∀ᶠ e' in 𝓝 e, F (e',u e') = 0 :=
      hnear.mono fun e' he' => (solution e' (ball_subset_closedBall he')).2.1
    have herr : ∀ᶠ e' in 𝓝 e, ‖u e - u e'‖ ≤ 2 * ‖L (F (e',u e))‖ := by
      refine hnear.mono fun e' he' => ?_
      change ‖u e - u e'‖ ≤ 2 * ‖L.toContinuousLinearMap (F (e',u e))‖
      rw [← hInv]
      exact (solution e' (ball_subset_closedBall he')).2.2.2 (u e) hstate
    have hdata : ‖fderiv ℝ F (e,u e) ∘L ContinuousLinearMap.inl ℝ D X‖ ≤ H₁ :=
      norm_fderiv_centeredSourceResidual_comp_inl_le rate N _ hw.differentiableAt (h₁ _ hinside)
    have hJA : fderiv ℝ F (e,u e) ∘L ContinuousLinearMap.inr ℝ D X = A (u e) e :=
      fderiv_centeredSourceResidual_comp_inr rate N _ hw.differentiableAt
    have half : ‖ContinuousLinearMap.id ℝ X - L.toContinuousLinearMap.comp (A (u e) e)‖ ≤ 1/2 := by
      rw [← hl, ← ContinuousLinearMap.comp_sub]
      calc
        _ ≤ ‖L.toContinuousLinearMap‖ * ‖A 0 0 - A (u e) e‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ B * (H₂*(‖u e‖+‖e‖)) :=
          mul_le_mul hL (by rw [norm_sub_rev]; exact
            norm_centeredSourceResidualStateDerivative_sub_le rate N hR hN h₂ (u e) e (hs.trans hhalf))
            (norm_nonneg _) hB.le
        _ = B*H₂*(‖u e‖+‖e‖) := by ring
        _ ≤ B*H₂*(r+d) := mul_le_mul_of_nonneg_left hs (by positivity)
        _ ≤ 1/2 := hsmall
    have halfJ : ‖ContinuousLinearMap.id ℝ X - L.toContinuousLinearMap.comp
        (fderiv ℝ F (e,u e) ∘L ContinuousLinearMap.inr ℝ D X)‖ ≤ 1/2 := by rw [hJA]; exact half
    obtain ⟨hu, hU₁⟩ := analyticAt_and_norm_fderiv_preconditioned_branch L hF hsol herr hL halfJ hdata
    have hz : F (e,u e) = 0 := (solution e hclose).2.1
    have hsolve' : ∀ᶠ e' in 𝓝 e, F (e',u e') = F (e,u e) :=
      hsol.mono fun _ h => h.trans hz.symm
    have hbound₂ (v w : D × X) :
        ‖fderiv ℝ (fderiv ℝ F) (e,u e) v w‖ ≤ H₂ * (‖v.1‖+‖v.2‖) * (‖w.1‖+‖w.2‖) := by
      have h := norm_iteratedFDeriv_centeredSourceResidual_apply_le rate N hN (j := 2)
        (by decide) (e,u e) hb (h₂ _ hinside) ![v,w]
      rw [iteratedFDeriv_two_apply, Fin.prod_univ_two] at h
      exact h.trans_eq (by change H₂ * ((‖v.1‖+‖v.2‖) * (‖w.1‖+‖w.2‖)) = _; ring)
    have hbound₃ (z v w : D × X) :
        ‖fderiv ℝ (fderiv ℝ (fderiv ℝ F)) (e,u e) z v w‖ ≤
          H₃ * (‖z.1‖+‖z.2‖) * (‖v.1‖+‖v.2‖) * (‖w.1‖+‖w.2‖) := by
      have h := norm_iteratedFDeriv_centeredSourceResidual_apply_le rate N hN (j := 3)
        (by decide) (e,u e) hb (h₃ _ hinside) ![z,v,w]
      rw [iteratedFDeriv_succ_apply_right, iteratedFDeriv_two_apply, Fin.prod_univ_three] at h
      exact h.trans_eq (by change H₃ * ((‖z.1‖+‖z.2‖) * (‖v.1‖+‖v.2‖) * (‖w.1‖+‖w.2‖)) = _; ring)
    have hU₂ : ‖iteratedFDeriv ℝ 2 u e‖ ≤ U₂ :=
      norm_iteratedFDeriv_two_preconditioned_branch_le hu hF hsolve' L hL halfJ hU₁ hH₂.le hbound₂
    have hU₃ : ‖iteratedFDeriv ℝ 3 u e‖ ≤ U₃ :=
      norm_iteratedFDeriv_three_preconditioned_branch_le hu hF hsolve' L hL halfJ
        (U₁ := U₁) hU₁ hU₂ hH₂.le hH₃ hbound₂ hbound₃
    exact ⟨hu,hU₁,hU₂,hU₃⟩
  exact ⟨u,hzero,solution,fun e he => (branch e he).1,fun e he => (branch e he).2⟩

/-- For a fixed additive source within the quarter-radius budget, the
perturbed branch is analytic on the interior reduced data ball. -/
theorem exists_analytic_centeredSourceResidual_forced_branch [CompleteSpace D]
    (rate : X →L[ℝ] Y) (N : SumDomain X D → Y) (f : Y)
    {R B H₁ H₂ : ℝ} (hR : 0 < R) (hB : 0 < B) (hH₁ : 0 < H₁) (hH₂ : 0 < H₂)
    (hN : AnalyticOnNhd ℝ N (ball 0 R))
    (h₁ : ∀ z, ‖z‖ ≤ R/2 → ‖fderiv ℝ N z‖ ≤ H₁)
    (h₂ : ∀ z, ‖z‖ ≤ R/2 → ‖iteratedFDeriv ℝ 2 N z‖ ≤ H₂)
    (hJ : (centeredSourceResidualStateDerivative rate N 0 0).IsInvertible)
    (hJnorm : ‖(centeredSourceResidualStateDerivative rate N 0 0).inverse‖ ≤ B)
    (hf : B * ‖f‖ ≤ min (R/4) ((4*B*H₂)⁻¹) / 4) :
    let r := min (R/4) ((4*B*H₂)⁻¹)
    let d := min r (r/(4*B*H₁))
    ∃ u : D → X,
      (∀ e ∈ closedBall 0 d, u e ∈ closedBall 0 r ∧ centeredSourceResidual rate N (u e) e = f ∧
        (∀ x ∈ closedBall 0 r, centeredSourceResidual rate N x e = f → x = u e) ∧
        ∀ x ∈ closedBall 0 r, ‖x-u e‖ ≤
          2 * ‖(centeredSourceResidualStateDerivative rate N 0 0).inverse
            (centeredSourceResidual rate N x e - f)‖) ∧
      AnalyticOnNhd ℝ u (ball 0 d) ∧ ∀ e ∈ ball 0 d, ‖fderiv ℝ u e‖ ≤ 2*B*H₁ := by
  classical
  intro r d
  let F₀ (z : D × X) := centeredSourceResidual rate N z.2 z.1
  let F (z : D × X) := F₀ z - f
  let A := centeredSourceResidualStateDerivative rate N
  let W : D × X →L[ℝ] SumDomain X D := dataStateToSum
  have hroot := fun e he => exists_zero_of_centeredSourceResidual_forced_radii
    rate N hR hB hH₁ hH₂ hN h₁ h₂ hJ hJnorm e f he hf
  let u (e : D) := if he : e ∈ closedBall (0 : D) d
    then (hroot e (mem_closedBall_zero_iff.mp he)).choose else 0
  have solution (e : D) (he : e ∈ closedBall (0 : D) d) :
      u e ∈ closedBall (0 : X) r ∧ F₀ (e,u e) = f ∧
        (∀ x ∈ closedBall (0 : X) r, F₀ (e,x) = f → x = u e) ∧
        ∀ x ∈ closedBall (0 : X) r, ‖x-u e‖ ≤ 2 * ‖(A 0 0).inverse (F (e,x))‖ := by
    simpa only [u, dite_eq_left he, F₀, F, A] using (hroot e (mem_closedBall_zero_iff.mp he)).choose_spec
  obtain ⟨L,hInv,hL,hl,_,hcurv,_⟩ := centeredSourceResidual_contraction_data rate N hR hN h₁ h₂ hJ hJnorm
  have hd : d ≤ r := min_le_left _ _
  have hhalf : r+d ≤ R/2 := by
    have hb : r ≤ R/4 := min_le_left _ _
    linarith
  have hsmall : B * H₂ * (r+d) ≤ 1/2 := by
    have hb : r ≤ (4*B*H₂)⁻¹ := min_le_right _ _
    have hp : 0 < 4*B*H₂ := by positivity
    have hi := mul_le_mul_of_nonneg_right hb hp.le
    rw [inv_mul_cancel₀ hp.ne'] at hi
    have hw := mul_le_mul_of_nonneg_left hd (show 0 ≤ B*H₂ by positivity)
    nlinarith only [hi,hw]
  have branch (e : D) (he : e ∈ ball (0 : D) d) :
      AnalyticAt ℝ u e ∧ ‖fderiv ℝ u e‖ ≤ 2*B*H₁ := by
    have hclose := ball_subset_closedBall he
    have hstate := (solution e hclose).1
    have hs : ‖u e‖+‖e‖ ≤ r+d :=
      add_le_add (mem_closedBall_zero_iff.mp hstate) (mem_closedBall_zero_iff.mp hclose)
    have hinside : ‖W (e,u e)‖ ≤ R/2 := by
      rw [norm_dataStateToSum, add_comm]
      exact hs.trans hhalf
    have hw := hN (W (e,u e)) (mem_ball_zero_iff.mpr (hinside.trans_lt (by linarith)))
    have hF₀ : AnalyticAt ℝ F₀ (e,u e) := by
      have hlinear := ((rate.comp (ContinuousLinearMap.snd ℝ D X)).analyticAt (e,u e))
      exact (hlinear.add analyticAt_const).sub (hw.comp (W.analyticAt (e,u e)))
    have hF : AnalyticAt ℝ F (e,u e) := hF₀.sub analyticAt_const
    have hshift : fderiv ℝ F (e,u e) = fderiv ℝ F₀ (e,u e) :=
      (hF₀.differentiableAt.hasFDerivAt.sub_const f).fderiv
    have hnear : ∀ᶠ e' in 𝓝 e, e' ∈ ball (0 : D) d := isOpen_ball.mem_nhds he
    have hsol : ∀ᶠ e' in 𝓝 e, F (e',u e') = 0 :=
      hnear.mono fun e' he' => sub_eq_zero.mpr (solution e' (ball_subset_closedBall he')).2.1
    have herr : ∀ᶠ e' in 𝓝 e, ‖u e - u e'‖ ≤ 2 * ‖L (F (e',u e))‖ := by
      refine hnear.mono fun e' he' => ?_
      change ‖u e - u e'‖ ≤ 2 * ‖L.toContinuousLinearMap (F (e',u e))‖
      rw [← hInv]
      exact (solution e' (ball_subset_closedBall he')).2.2.2 (u e) hstate
    have hdata : ‖fderiv ℝ F (e,u e) ∘L ContinuousLinearMap.inl ℝ D X‖ ≤ H₁ := by
      rw [hshift]
      exact norm_fderiv_centeredSourceResidual_comp_inl_le rate N _ hw.differentiableAt (h₁ _ hinside)
    have hJA : fderiv ℝ F (e,u e) ∘L ContinuousLinearMap.inr ℝ D X = A (u e) e := by
      rw [hshift]
      exact fderiv_centeredSourceResidual_comp_inr rate N _ hw.differentiableAt
    have halfJ : ‖ContinuousLinearMap.id ℝ X - L.toContinuousLinearMap.comp
        (fderiv ℝ F (e,u e) ∘L ContinuousLinearMap.inr ℝ D X)‖ ≤ 1/2 := by
      rw [hJA, ← hl, ← ContinuousLinearMap.comp_sub]
      calc
        _ ≤ ‖L.toContinuousLinearMap‖ * ‖A 0 0 - A (u e) e‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ B * (H₂*(‖u e‖+‖e‖)) :=
          mul_le_mul hL (by rw [norm_sub_rev]; exact hcurv (u e) e (hs.trans hhalf))
            (norm_nonneg _) hB.le
        _ = B*H₂*(‖u e‖+‖e‖) := by ring
        _ ≤ B*H₂*(r+d) := mul_le_mul_of_nonneg_left hs (by positivity)
        _ ≤ 1/2 := hsmall
    exact analyticAt_and_norm_fderiv_preconditioned_branch L hF hsol herr hL halfJ hdata
  exact ⟨u,solution, fun e he => (branch e he).1,fun e he => (branch e he).2⟩

/-- The state tangent of a centered source branch solves the state
linearization with the direct data variation as right hand side. -/
theorem centeredSourceBranch_first_variation [CompleteSpace D]
    (rate : X →L[ℝ] Y) (N : SumDomain X D → Y) {R : ℝ}
    (hN : AnalyticOnNhd ℝ N (ball 0 R)) {u : D → X} {e : D}
    (hu : AnalyticAt ℝ u e) (he : dataStateToSum (e,u e) ∈ ball (0 : SumDomain X D) R)
    (hsol : ∀ᶠ d in 𝓝 e, centeredSourceResidual rate N (u d) d = centeredSourceResidual rate N (u e) e)
    (hJ : (centeredSourceResidualStateDerivative rate N (u e) e).IsInvertible) (v : D) :
    centeredSourceResidualStateDerivative rate N (u e) e (fderiv ℝ u e v) =
      fderiv ℝ N (dataStateToSum (e,u e)) (dataStateToSum (v,(0 : X))) := by
  let z := (e,u e)
  let W : D × X →L[ℝ] SumDomain X D := dataStateToSum
  let F (z : D × X) := centeredSourceResidual rate N z.2 z.1
  let A := centeredSourceResidualStateDerivative rate N (u e) e
  let G := fderiv ℝ N (W z)
  have hNz := hN (W z) he
  have hF : AnalyticAt ℝ F z := by
    have hl := (rate.comp (ContinuousLinearMap.snd ℝ D X)).analyticAt z
    exact (hl.add analyticAt_const).sub (hNz.comp (W.analyticAt z))
  have hJA : fderiv ℝ F z ∘L ContinuousLinearMap.inr ℝ D X = A :=
    fderiv_centeredSourceResidual_comp_inr rate N z hNz.differentiableAt
  have hJ' : (fderiv ℝ F z ∘L ContinuousLinearMap.inr ℝ D X).IsInvertible := hJA.symm ▸ hJ
  have heq := (analyticAt_branch_of_eventually_residual_eq hu.continuousAt hF hsol hJ').2
  have hD : (fderiv ℝ F z ∘L ContinuousLinearMap.inl ℝ D X) v = -G (W (v,0)) := by
    rw [(hasFDerivAt_centeredSourceResidual_product rate N z hNz.differentiableAt).fderiv]
    change rate 0 - G (W (v,0)) = -G (W (v,0))
    rw [map_zero, zero_sub]
  change A (fderiv ℝ u e v) = G (W (v,0))
  rw [heq,hJA]
  change A (-(A.inverse ((fderiv ℝ F z ∘L ContinuousLinearMap.inl ℝ D X) v))) = G (W (v,0))
  rw [hD, map_neg A.inverse, neg_neg, hJ.self_apply_inverse]

/-- The mixed second variation has the same state operator as the first
variation. Its source is the nonlinear Hessian on the two full directions. -/
theorem centeredSourceBranch_mixed_variation_eq [CompleteSpace D]
    (rate : X →L[ℝ] Y) (N : SumDomain X D → Y) {R : ℝ}
    (hN : AnalyticOnNhd ℝ N (ball 0 R)) {u : D → X} {e : D}
    (hu : AnalyticAt ℝ u e) (he : dataStateToSum (e,u e) ∈ ball (0 : SumDomain X D) R)
    (hsol : ∀ᶠ d in 𝓝 e, centeredSourceResidual rate N (u d) d = centeredSourceResidual rate N (u e) e)
    (v w : D) :
    centeredSourceResidualStateDerivative rate N (u e) e (fderiv ℝ (fderiv ℝ u) e v w) =
      fderiv ℝ (fderiv ℝ N) (dataStateToSum (e,u e))
        (dataStateToSum (v,fderiv ℝ u e v)) (dataStateToSum (w,fderiv ℝ u e w)) := by
  let z := (e,u e)
  let W : D × X →L[ℝ] SumDomain X D := dataStateToSum
  let F (z : D × X) := centeredSourceResidual rate N z.2 z.1
  let A := centeredSourceResidualStateDerivative rate N (u e) e
  let m₁ := (v,fderiv ℝ u e v)
  let m₂ := (w,fderiv ℝ u e w)
  have hNz := hN (W z) he
  have hF : AnalyticAt ℝ F z := by
    have hl := (rate.comp (ContinuousLinearMap.snd ℝ D X)).analyticAt z
    exact (hl.add analyticAt_const).sub (hNz.comp (W.analyticAt z))
  have hJA : fderiv ℝ F z ∘L ContinuousLinearMap.inr ℝ D X = A :=
    fderiv_centeredSourceResidual_comp_inr rate N z hNz.differentiableAt
  have hEq := branch_second_derivative_equation hu hF hsol v w
  change (fderiv ℝ F z ∘L ContinuousLinearMap.inr ℝ D X) (fderiv ℝ (fderiv ℝ u) e v w) =
    -fderiv ℝ (fderiv ℝ F) z m₁ m₂ at hEq
  rw [hJA] at hEq
  have hMixed := iteratedFDeriv_centeredSourceResidual_apply rate N hN (j := 2) le_rfl z he ![m₁,m₂]
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hMixed
  rw [hEq]
  exact (congrArg Neg.neg hMixed).trans (neg_neg _)

end DufetelleMath.Analysis
